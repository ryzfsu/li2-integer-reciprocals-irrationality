/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082P07U : Rat := ((49819220481864186467 : Rat) / 39247151049353680625)
def q11EdgeS002G009082P07LogArgument : Rat := ((2519780064104800616976370835753745942089 : Rat) / 1540338865490783714226084541234500390625)
def q11EdgeS002G009082P07AtanArgument : Rat := ((49819220481864186467 : Rat) / 6150230457812500000)
theorem q11EdgeS002G009082P07U_exact : q11EdgeS002G009082X - pinnedEdge 7 = q11EdgeS002G009082P07U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39247151049353680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (36 : Int) * 313977208394829445000) * (39247151049353680625 : Int) = (49819220481864186467 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 7) = N3.frac (49819220481864186467) (39247151049353680625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P07U = N3.frac (49819220481864186467) (39247151049353680625) := rfl
  have hInt9 : (39247151049353680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39247151049353680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49819220481864186467 : Int) * 39247151049353680625 = (49819220481864186467 : Int) * 39247151049353680625 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 7) = q11EdgeS002G009082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P07LogArgument_exact : q11EdgeS002G009082P07U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P07LogArgument := by
  have hBridge1 : q11EdgeS002G009082P07U = N3.frac (49819220481864186467) (39247151049353680625) := rfl
  have hInt2 : (39247151049353680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39247151049353680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49819220481864186467 : Int) * (49819220481864186467 : Int) * (1540338865490783714226084541234500390625 : Int) = (2481954729420596063634085679503745942089 : Int) * 39247151049353680625 * 39247151049353680625 := rfl
  have hBridge6 : (q11EdgeS002G009082P07U * q11EdgeS002G009082P07U) = N3.frac (2481954729420596063634085679503745942089) (1540338865490783714226084541234500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07U ^ 2) = (q11EdgeS002G009082P07U * q11EdgeS002G009082P07U) := pow_two q11EdgeS002G009082P07U
  have hBridge8 : (q11EdgeS002G009082P07U ^ 2) = N3.frac (2481954729420596063634085679503745942089) (1540338865490783714226084541234500390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2481954729420596063634085679503745942089 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 1540338865490783714226084541234500390625) * (1540338865490783714226084541234500390625 : Int) = (2519780064104800616976370835753745942089 : Int) * 1540338865490783714226084541234500390625 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P07U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (2519780064104800616976370835753745942089) (1540338865490783714226084541234500390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P07LogArgument = N3.frac (2519780064104800616976370835753745942089) (1540338865490783714226084541234500390625) := rfl
  have hInt23 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2519780064104800616976370835753745942089 : Int) * 1540338865490783714226084541234500390625 = (2519780064104800616976370835753745942089 : Int) * 1540338865490783714226084541234500390625 := rfl
  have hBridge26 : ((q11EdgeS002G009082P07U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P07AtanArgument_exact : q11EdgeS002G009082P07U / q11EdgeS002G009082Y = q11EdgeS002G009082P07AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P07U = N3.frac (49819220481864186467) (39247151049353680625) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (39247151049353680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6150230457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49819220481864186467 : Int) * 62795441678965889 * (6150230457812500000 : Int) = (49819220481864186467 : Int) * 39247151049353680625 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P07U / q11EdgeS002G009082Y) = N3.frac (49819220481864186467) (6150230457812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P07AtanArgument = N3.frac (49819220481864186467) (6150230457812500000) := rfl
  have hInt10 : (6150230457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6150230457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49819220481864186467 : Int) * 6150230457812500000 = (49819220481864186467 : Int) * 6150230457812500000 := rfl
  have hBridge13 : (q11EdgeS002G009082P07U / q11EdgeS002G009082Y) = q11EdgeS002G009082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P07LogK : Int := 1
def q11EdgeS002G009082P07LogDown : Rat := ((899324019535 : Rat) / 1099511627776)
def q11EdgeS002G009082P07LogUp : Rat := ((56207751221 : Rat) / 68719476736)
def q11EdgeS002G009082P07LogY : Rat := ((-200187608241 : Rat) / 1998835647311)
theorem q11EdgeS002G009082P07LogK_exact : logRed q11EdgeS002G009082P07LogArgument = q11EdgeS002G009082P07LogK := by
  have hBridge1 : q11EdgeS002G009082P07LogArgument = N3.frac (2519780064104800616976370835753745942089) (1540338865490783714226084541234500390625) := rfl
  have hInt2 : (1540338865490783714226084541234500390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-436825317678771830528609600308569271066 : Int) * 2519780064104800616976370835753745942089 + (714585440673477183651273394277210938059 : Int) * 1540338865490783714226084541234500390625 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P07LogArgument.num = (2519780064104800616976370835753745942089 : Int) ∧ q11EdgeS002G009082P07LogArgument.den = (1540338865490783714226084541234500390625 : Nat) := N3.canonical hInt2 (-436825317678771830528609600308569271066) (714585440673477183651273394277210938059) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2519780064104800616976370835753745942089 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2519780064104800616976370835753745942089 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2519780064104800616976370835753745942089 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1540338865490783714226084541234500390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1540338865490783714226084541234500390625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1540338865490783714226084541234500390625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2519780064104800616976370835753745942089 : Int) * 1 * (1540338865490783714226084541234500390625 : Int) = (2519780064104800616976370835753745942089 : Int) * 1540338865490783714226084541234500390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P07LogArgument / pow2z (0 : Int)) = N3.frac (2519780064104800616976370835753745942089) (1540338865490783714226084541234500390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1540338865490783714226084541234500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1540338865490783714226084541234500390624 rfl
  have hInt41 : (4 : Int) * 1540338865490783714226084541234500390625 < (2519780064104800616976370835753745942089 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1397984730351266994024774342323236263766 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G009082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2519780064104800616976370835753745942089 : Int) - (Nat.log2 1540338865490783714226084541234500390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G009082P07LogArgument (0) he hBridge42
theorem q11EdgeS002G009082P07LogDown_exact : rdn (q11EdgeS002G009082P07LogArgument / pow2z q11EdgeS002G009082P07LogK) = q11EdgeS002G009082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogArgument = N3.frac (2519780064104800616976370835753745942089) (1540338865490783714226084541234500390625) := rfl
  have hInt10 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3080677730981567428452169082469000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2519780064104800616976370835753745942089 : Int) * 1 * (3080677730981567428452169082469000781250 : Int) = (2519780064104800616976370835753745942089 : Int) * 1540338865490783714226084541234500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P07LogArgument / pow2z q11EdgeS002G009082P07LogK) = N3.frac (2519780064104800616976370835753745942089) (3080677730981567428452169082469000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3080677730981567428452169082469000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (899324019535 : Int) * 3080677730981567428452169082469000781250 ≤ (2519780064104800616976370835753745942089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3076333877380374213140056047025758145314 rfl
  have hInt18 : (2519780064104800616976370835753745942089 : Int) * 1099511627776 < ((899324019535 : Int)+1) * 3080677730981567428452169082469000781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4343853601193215312113035443242635935 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P07LogArgument / pow2z q11EdgeS002G009082P07LogK)) = N3.frac (899324019535) 1099511627776 := root129_rdn_cert (899324019535 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P07LogDown = N3.frac (899324019535) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899324019535 : Int) * 1099511627776 = (899324019535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P07LogArgument / pow2z q11EdgeS002G009082P07LogK)) = q11EdgeS002G009082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P07LogUp_exact : rup (q11EdgeS002G009082P07LogArgument / pow2z q11EdgeS002G009082P07LogK) = q11EdgeS002G009082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogArgument = N3.frac (2519780064104800616976370835753745942089) (1540338865490783714226084541234500390625) := rfl
  have hInt10 : (1540338865490783714226084541234500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3080677730981567428452169082469000781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2519780064104800616976370835753745942089 : Int) * 1 * (3080677730981567428452169082469000781250 : Int) = (2519780064104800616976370835753745942089 : Int) * 1540338865490783714226084541234500390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P07LogArgument / pow2z q11EdgeS002G009082P07LogK) = N3.frac (2519780064104800616976370835753745942089) (3080677730981567428452169082469000781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3080677730981567428452169082469000781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((899324019536 : Int)-1) * 3080677730981567428452169082469000781250 < (2519780064104800616976370835753745942089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3076333877380374213140056047025758145313 rfl
  have hInt18 : (2519780064104800616976370835753745942089 : Int) * 1099511627776 ≤ (899324019536 : Int) * 3080677730981567428452169082469000781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4343853601193215312113035443242635936 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P07LogArgument / pow2z q11EdgeS002G009082P07LogK)) = N3.frac (899324019536) 1099511627776 := root129_rup_cert (899324019536 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P07LogUp = N3.frac (56207751221) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (899324019536 : Int) * 68719476736 = (56207751221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P07LogArgument / pow2z q11EdgeS002G009082P07LogK)) = q11EdgeS002G009082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P07LogY_exact : logCoordinate q11EdgeS002G009082P07LogDown = q11EdgeS002G009082P07LogY := by
  have hBridge1 : q11EdgeS002G009082P07LogDown = N3.frac (899324019535) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((899324019535 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-200187608241 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P07LogDown - (1 : Rat)) = N3.frac (-200187608241) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((899324019535 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1998835647311 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P07LogDown + (1 : Rat)) = N3.frac (1998835647311) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-200187608241 : Int) * 1099511627776 * (1998835647311 : Int) = (-200187608241 : Int) * 1099511627776 * (1998835647311 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P07LogDown - (1 : Rat)) / (q11EdgeS002G009082P07LogDown + (1 : Rat))) = N3.frac (-200187608241) (1998835647311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P07LogDown = ((q11EdgeS002G009082P07LogDown - (1 : Rat)) / (q11EdgeS002G009082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P07LogDown = N3.frac (-200187608241) (1998835647311) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt23 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-200187608241 : Int) * 1998835647311 = (-200187608241 : Int) * 1998835647311 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P07LogDown = q11EdgeS002G009082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P07LogH0 : Rat := ((393269255748292021027812447826256238193312556237484690767563997538656918069961523064830120275980738351110594011070747121491852 : Rat) / 391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385)
def q11EdgeS002G009082P07LogH1 : Rat := ((98696566559939661764384750464361604067047434327204442946188399351681400763885365155898162281615474721 : Rat) / 294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555)
def q11EdgeS002G009082P07LogH2 : Rat := ((4946271999779890292722130886822965815369076334119399086844160367594839904352 : Rat) / 24554056220301774385092893423434057838909282177416115463894834096495723213985)
def q11EdgeS002G009082P07LogH3 : Rat := ((176971609552836470111154328244796862035975843571831 : Rat) / 1229133539367425964006825752962749882742468142047757)
def q11EdgeS002G009082P07LogH4 : Rat := ((44309459101012297016864660 : Rat) / 395539050551157253771541379)
def q11EdgeS002G009082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P07LogP1 : Rat := ((40075078493252091114081 : Rat) / 3995343944961184381530721)
def q11EdgeS002G009082P07LogP2 : Rat := ((1606011916240316293417431335049664599756474561 : Rat) / 15962773238537999532556178609905842633019066779841)
def q11EdgeS002G009082P07LogP3 : Rat := ((64361053604428878243042762957888507640602135849450713206375425393441 : Rat) / 63776769403381232169072450450478072308855278382899001204921647003884995361)
def q11EdgeS002G009082P07LogP4 : Rat := ((2579274275105892717732446093284992549241139340728692435856283020252508683023785839440142721 : Rat) / 254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281)
def q11EdgeS002G009082P07LogP5 : Rat := ((103364619030494538675496778340748513829496316489228604251717963638359802170121372501424206983284416820850532754401 : Rat) / 1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601)
def q11EdgeS002G009082P07LogP6 : Rat := ((4142345221072167499996313150141211117078206505450929266511286332387497172555360513048059507430274569136912727934342153189732329645820481 : Rat) / 4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321)
theorem q11EdgeS002G009082P07LogH6_exact : hsum (q11EdgeS002G009082P07LogY ^ 2) 6 0 = q11EdgeS002G009082P07LogH6 := by
  have hBridge1 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt2 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge6 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge8 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P07LogH5_exact : hsum (q11EdgeS002G009082P07LogY ^ 2) 5 1 = q11EdgeS002G009082P07LogH5 := by
  have hBridge1 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt2 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge6 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge8 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40075078493252091114081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3995343944961184381530721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH6)) = q11EdgeS002G009082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 5 0 q11EdgeS002G009082P07LogH6 q11EdgeS002G009082P07LogH5 q11EdgeS002G009082P07LogH6_exact hBridge32
theorem q11EdgeS002G009082P07LogH4_exact : hsum (q11EdgeS002G009082P07LogY ^ 2) 4 2 = q11EdgeS002G009082P07LogH4 := by
  have hBridge1 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt2 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge6 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge8 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogH4 = N3.frac (44309459101012297016864660) (395539050551157253771541379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43948783394573028196837931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40075078493252091114081 : Int) * (1 : Int) * (43948783394573028196837931 : Int) = (40075078493252091114081 : Int) * 3995343944961184381530721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH5) = N3.frac (40075078493252091114081) (43948783394573028196837931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43948783394573028196837931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395539050551157253771541379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43948783394573028196837931 + (40075078493252091114081 : Int) * 9) * (395539050551157253771541379 : Int) = (44309459101012297016864660 : Int) * 9 * 43948783394573028196837931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH5)) = N3.frac (44309459101012297016864660) (395539050551157253771541379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395539050551157253771541379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395539050551157253771541379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44309459101012297016864660 : Int) * 395539050551157253771541379 = (44309459101012297016864660 : Int) * 395539050551157253771541379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH5)) = q11EdgeS002G009082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 4 1 q11EdgeS002G009082P07LogH5 q11EdgeS002G009082P07LogH4 q11EdgeS002G009082P07LogH5_exact hBridge32
theorem q11EdgeS002G009082P07LogH3_exact : hsum (q11EdgeS002G009082P07LogY ^ 2) 3 3 = q11EdgeS002G009082P07LogH3 := by
  have hBridge1 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt2 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge6 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge8 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogH3 = N3.frac (176971609552836470111154328244796862035975843571831) (1229133539367425964006825752962749882742468142047757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P07LogH4 = N3.frac (44309459101012297016864660) (395539050551157253771541379) := rfl
  have hInt19 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395539050551157253771541379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (175590505623917994858117964708964268963209734578251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40075078493252091114081 : Int) * (44309459101012297016864660 : Int) * (175590505623917994858117964708964268963209734578251 : Int) = (197300561274067893290909076547513296109444141940 : Int) * 3995343944961184381530721 * 395539050551157253771541379 := rfl
  have hBridge23 : ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH4) = N3.frac (197300561274067893290909076547513296109444141940) (175590505623917994858117964708964268963209734578251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (175590505623917994858117964708964268963209734578251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1229133539367425964006825752962749882742468142047757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 175590505623917994858117964708964268963209734578251 + (197300561274067893290909076547513296109444141940 : Int) * 7) * (1229133539367425964006825752962749882742468142047757 : Int) = (176971609552836470111154328244796862035975843571831 : Int) * 7 * 175590505623917994858117964708964268963209734578251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH4)) = N3.frac (176971609552836470111154328244796862035975843571831) (1229133539367425964006825752962749882742468142047757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1229133539367425964006825752962749882742468142047757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1229133539367425964006825752962749882742468142047757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (176971609552836470111154328244796862035975843571831 : Int) * 1229133539367425964006825752962749882742468142047757 = (176971609552836470111154328244796862035975843571831 : Int) * 1229133539367425964006825752962749882742468142047757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH4)) = q11EdgeS002G009082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 3 2 q11EdgeS002G009082P07LogH4 q11EdgeS002G009082P07LogH3 q11EdgeS002G009082P07LogH4_exact hBridge32
theorem q11EdgeS002G009082P07LogH2_exact : hsum (q11EdgeS002G009082P07LogY ^ 2) 2 4 = q11EdgeS002G009082P07LogH2 := by
  have hBridge1 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt2 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge6 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge8 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogH2 = N3.frac (4946271999779890292722130886822965815369076334119399086844160367594839904352) (24554056220301774385092893423434057838909282177416115463894834096495723213985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P07LogH3 = N3.frac (176971609552836470111154328244796862035975843571831) (1229133539367425964006825752962749882742468142047757) := rfl
  have hInt19 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1229133539367425964006825752962749882742468142047757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4910811244060354877018578684686811567781856435483223092778966819299144642797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40075078493252091114081 : Int) * (176971609552836470111154328244796862035975843571831 : Int) * (4910811244060354877018578684686811567781856435483223092778966819299144642797 : Int) = (7092151143907083140710440427230849517443979727235198813038709659139052311 : Int) * 3995343944961184381530721 * 1229133539367425964006825752962749882742468142047757 := rfl
  have hBridge23 : ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH3) = N3.frac (7092151143907083140710440427230849517443979727235198813038709659139052311) (4910811244060354877018578684686811567781856435483223092778966819299144642797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4910811244060354877018578684686811567781856435483223092778966819299144642797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24554056220301774385092893423434057838909282177416115463894834096495723213985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4910811244060354877018578684686811567781856435483223092778966819299144642797 + (7092151143907083140710440427230849517443979727235198813038709659139052311 : Int) * 5) * (24554056220301774385092893423434057838909282177416115463894834096495723213985 : Int) = (4946271999779890292722130886822965815369076334119399086844160367594839904352 : Int) * 5 * 4910811244060354877018578684686811567781856435483223092778966819299144642797 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH3)) = N3.frac (4946271999779890292722130886822965815369076334119399086844160367594839904352) (24554056220301774385092893423434057838909282177416115463894834096495723213985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24554056220301774385092893423434057838909282177416115463894834096495723213985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24554056220301774385092893423434057838909282177416115463894834096495723213985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4946271999779890292722130886822965815369076334119399086844160367594839904352 : Int) * 24554056220301774385092893423434057838909282177416115463894834096495723213985 = (4946271999779890292722130886822965815369076334119399086844160367594839904352 : Int) * 24554056220301774385092893423434057838909282177416115463894834096495723213985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH3)) = q11EdgeS002G009082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 2 3 q11EdgeS002G009082P07LogH3 q11EdgeS002G009082P07LogH2 q11EdgeS002G009082P07LogH3_exact hBridge32
theorem q11EdgeS002G009082P07LogH1_exact : hsum (q11EdgeS002G009082P07LogY ^ 2) 1 5 = q11EdgeS002G009082P07LogH1 := by
  have hBridge1 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt2 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge6 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge8 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogH1 = N3.frac (98696566559939661764384750464361604067047434327204442946188399351681400763885365155898162281615474721) (294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P07LogH2 = N3.frac (4946271999779890292722130886822965815369076334119399086844160367594839904352) (24554056220301774385092893423434057838909282177416115463894834096495723213985) := rfl
  have hInt19 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24554056220301774385092893423434057838909282177416115463894834096495723213985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (98101899844019199484116529533586637066165249381715173201854790328387641540146852089947809488134333185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40075078493252091114081 : Int) * (4946271999779890292722130886822965815369076334119399086844160367594839904352 : Int) * (98101899844019199484116529533586637066165249381715173201854790328387641540146852089947809488134333185 : Int) = (198222238640154093422740310258322333627394981829756581444536341097919741246171021983450931160380512 : Int) * 3995343944961184381530721 * 24554056220301774385092893423434057838909282177416115463894834096495723213985 := rfl
  have hBridge23 : ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH2) = N3.frac (198222238640154093422740310258322333627394981829756581444536341097919741246171021983450931160380512) (98101899844019199484116529533586637066165249381715173201854790328387641540146852089947809488134333185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (98101899844019199484116529533586637066165249381715173201854790328387641540146852089947809488134333185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 98101899844019199484116529533586637066165249381715173201854790328387641540146852089947809488134333185 + (198222238640154093422740310258322333627394981829756581444536341097919741246171021983450931160380512 : Int) * 3) * (294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555 : Int) = (98696566559939661764384750464361604067047434327204442946188399351681400763885365155898162281615474721 : Int) * 3 * 98101899844019199484116529533586637066165249381715173201854790328387641540146852089947809488134333185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH2)) = N3.frac (98696566559939661764384750464361604067047434327204442946188399351681400763885365155898162281615474721) (294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98696566559939661764384750464361604067047434327204442946188399351681400763885365155898162281615474721 : Int) * 294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555 = (98696566559939661764384750464361604067047434327204442946188399351681400763885365155898162281615474721 : Int) * 294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH2)) = q11EdgeS002G009082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 1 4 q11EdgeS002G009082P07LogH2 q11EdgeS002G009082P07LogH1 q11EdgeS002G009082P07LogH2_exact hBridge32
theorem q11EdgeS002G009082P07LogH0_exact : hsum (q11EdgeS002G009082P07LogY ^ 2) 0 6 = q11EdgeS002G009082P07LogH0 := by
  have hBridge1 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt2 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge6 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge8 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P07LogH0 = N3.frac (393269255748292021027812447826256238193312556237484690767563997538656918069961523064830120275980738351110594011070747121491852) (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P07LogH1 = N3.frac (98696566559939661764384750464361604067047434327204442946188399351681400763885365155898162281615474721) (294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555) := rfl
  have hInt19 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (40075078493252091114081 : Int) * (98696566559939661764384750464361604067047434327204442946188399351681400763885365155898162281615474721 : Int) * (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 : Int) = (1318424217301353820657218168569943850664800688090894301555552643297740027555326556905240180494171328755095084446622194215467 : Int) * 3995343944961184381530721 * 294305699532057598452349588600759911198495748145145519605564370985162924620440556269843428464402999555 := rfl
  have hBridge23 : ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH1) = N3.frac (1318424217301353820657218168569943850664800688090894301555552643297740027555326556905240180494171328755095084446622194215467) (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 + (1318424217301353820657218168569943850664800688090894301555552643297740027555326556905240180494171328755095084446622194215467 : Int) * 1) * (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 : Int) = (393269255748292021027812447826256238193312556237484690767563997538656918069961523064830120275980738351110594011070747121491852 : Int) * 1 * 391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH1)) = N3.frac (393269255748292021027812447826256238193312556237484690767563997538656918069961523064830120275980738351110594011070747121491852) (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (393269255748292021027812447826256238193312556237484690767563997538656918069961523064830120275980738351110594011070747121491852 : Int) * 391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 = (393269255748292021027812447826256238193312556237484690767563997538656918069961523064830120275980738351110594011070747121491852 : Int) * 391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P07LogY ^ 2) * q11EdgeS002G009082P07LogH1)) = q11EdgeS002G009082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 0 5 q11EdgeS002G009082P07LogH1 q11EdgeS002G009082P07LogH0 q11EdgeS002G009082P07LogH1_exact hBridge32
theorem q11EdgeS002G009082P07LogP0_exact : (q11EdgeS002G009082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P07LogP0 := by
  have hBridge1 : q11EdgeS002G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P07LogP1_exact : (q11EdgeS002G009082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P07LogP1 := by
  have hBridge1 : q11EdgeS002G009082P07LogP1 = N3.frac (40075078493252091114081) (3995343944961184381530721) := rfl
  have hBridge2 : q11EdgeS002G009082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt4 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge8 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge10 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (40075078493252091114081 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1 * 3995343944961184381530721 := rfl
  have hBridge15 : (q11EdgeS002G009082P07LogP0 * (q11EdgeS002G009082P07LogY ^ 2)) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40075078493252091114081 : Int) * 3995343944961184381530721 = (40075078493252091114081 : Int) * 3995343944961184381530721 := rfl
  have hBridge19 : (q11EdgeS002G009082P07LogP0 * (q11EdgeS002G009082P07LogY ^ 2)) = q11EdgeS002G009082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 0 q11EdgeS002G009082P07LogP0 q11EdgeS002G009082P07LogP1 q11EdgeS002G009082P07LogP0_exact hBridge19
theorem q11EdgeS002G009082P07LogP2_exact : (q11EdgeS002G009082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P07LogP2 := by
  have hBridge1 : q11EdgeS002G009082P07LogP2 = N3.frac (1606011916240316293417431335049664599756474561) (15962773238537999532556178609905842633019066779841) := rfl
  have hBridge2 : q11EdgeS002G009082P07LogP1 = N3.frac (40075078493252091114081) (3995343944961184381530721) := rfl
  have hBridge3 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt4 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge8 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge10 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge9.trans hBridge8
  have hInt11 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15962773238537999532556178609905842633019066779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40075078493252091114081 : Int) * (40075078493252091114081 : Int) * (15962773238537999532556178609905842633019066779841 : Int) = (1606011916240316293417431335049664599756474561 : Int) * 3995343944961184381530721 * 3995343944961184381530721 := rfl
  have hBridge15 : (q11EdgeS002G009082P07LogP1 * (q11EdgeS002G009082P07LogY ^ 2)) = N3.frac (1606011916240316293417431335049664599756474561) (15962773238537999532556178609905842633019066779841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15962773238537999532556178609905842633019066779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15962773238537999532556178609905842633019066779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1606011916240316293417431335049664599756474561 : Int) * 15962773238537999532556178609905842633019066779841 = (1606011916240316293417431335049664599756474561 : Int) * 15962773238537999532556178609905842633019066779841 := rfl
  have hBridge19 : (q11EdgeS002G009082P07LogP1 * (q11EdgeS002G009082P07LogY ^ 2)) = q11EdgeS002G009082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 1 q11EdgeS002G009082P07LogP1 q11EdgeS002G009082P07LogP2 q11EdgeS002G009082P07LogP1_exact hBridge19
theorem q11EdgeS002G009082P07LogP3_exact : (q11EdgeS002G009082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P07LogP3 := by
  have hBridge1 : q11EdgeS002G009082P07LogP3 = N3.frac (64361053604428878243042762957888507640602135849450713206375425393441) (63776769403381232169072450450478072308855278382899001204921647003884995361) := rfl
  have hBridge2 : q11EdgeS002G009082P07LogP2 = N3.frac (1606011916240316293417431335049664599756474561) (15962773238537999532556178609905842633019066779841) := rfl
  have hBridge3 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt4 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge8 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge10 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge9.trans hBridge8
  have hInt11 : (15962773238537999532556178609905842633019066779841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63776769403381232169072450450478072308855278382899001204921647003884995361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1606011916240316293417431335049664599756474561 : Int) * (40075078493252091114081 : Int) * (63776769403381232169072450450478072308855278382899001204921647003884995361 : Int) = (64361053604428878243042762957888507640602135849450713206375425393441 : Int) * 15962773238537999532556178609905842633019066779841 * 3995343944961184381530721 := rfl
  have hBridge15 : (q11EdgeS002G009082P07LogP2 * (q11EdgeS002G009082P07LogY ^ 2)) = N3.frac (64361053604428878243042762957888507640602135849450713206375425393441) (63776769403381232169072450450478072308855278382899001204921647003884995361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63776769403381232169072450450478072308855278382899001204921647003884995361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63776769403381232169072450450478072308855278382899001204921647003884995361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64361053604428878243042762957888507640602135849450713206375425393441 : Int) * 63776769403381232169072450450478072308855278382899001204921647003884995361 = (64361053604428878243042762957888507640602135849450713206375425393441 : Int) * 63776769403381232169072450450478072308855278382899001204921647003884995361 := rfl
  have hBridge19 : (q11EdgeS002G009082P07LogP2 * (q11EdgeS002G009082P07LogY ^ 2)) = q11EdgeS002G009082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 2 q11EdgeS002G009082P07LogP2 q11EdgeS002G009082P07LogP3 q11EdgeS002G009082P07LogP2_exact hBridge19
theorem q11EdgeS002G009082P07LogP4_exact : (q11EdgeS002G009082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P07LogP4 := by
  have hBridge1 : q11EdgeS002G009082P07LogP4 = N3.frac (2579274275105892717732446093284992549241139340728692435856283020252508683023785839440142721) (254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281) := rfl
  have hBridge2 : q11EdgeS002G009082P07LogP3 = N3.frac (64361053604428878243042762957888507640602135849450713206375425393441) (63776769403381232169072450450478072308855278382899001204921647003884995361) := rfl
  have hBridge3 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt4 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge8 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge10 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge9.trans hBridge8
  have hInt11 : (63776769403381232169072450450478072308855278382899001204921647003884995361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64361053604428878243042762957888507640602135849450713206375425393441 : Int) * (40075078493252091114081 : Int) * (254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281 : Int) = (2579274275105892717732446093284992549241139340728692435856283020252508683023785839440142721 : Int) * 63776769403381232169072450450478072308855278382899001204921647003884995361 * 3995343944961184381530721 := rfl
  have hBridge15 : (q11EdgeS002G009082P07LogP3 * (q11EdgeS002G009082P07LogY ^ 2)) = N3.frac (2579274275105892717732446093284992549241139340728692435856283020252508683023785839440142721) (254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2579274275105892717732446093284992549241139340728692435856283020252508683023785839440142721 : Int) * 254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281 = (2579274275105892717732446093284992549241139340728692435856283020252508683023785839440142721 : Int) * 254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281 := rfl
  have hBridge19 : (q11EdgeS002G009082P07LogP3 * (q11EdgeS002G009082P07LogY ^ 2)) = q11EdgeS002G009082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 3 q11EdgeS002G009082P07LogP3 q11EdgeS002G009082P07LogP4 q11EdgeS002G009082P07LogP3_exact hBridge19
theorem q11EdgeS002G009082P07LogP5_exact : (q11EdgeS002G009082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P07LogP5 := by
  have hBridge1 : q11EdgeS002G009082P07LogP5 = N3.frac (103364619030494538675496778340748513829496316489228604251717963638359802170121372501424206983284416820850532754401) (1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601) := rfl
  have hBridge2 : q11EdgeS002G009082P07LogP4 = N3.frac (2579274275105892717732446093284992549241139340728692435856283020252508683023785839440142721) (254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281) := rfl
  have hBridge3 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt4 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge8 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge10 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge9.trans hBridge8
  have hInt11 : (254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2579274275105892717732446093284992549241139340728692435856283020252508683023785839440142721 : Int) * (40075078493252091114081 : Int) * (1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601 : Int) = (103364619030494538675496778340748513829496316489228604251717963638359802170121372501424206983284416820850532754401 : Int) * 254810129464984933724977998788536719652377271121338112212609845008799068935446369064799505163985281 * 3995343944961184381530721 := rfl
  have hBridge15 : (q11EdgeS002G009082P07LogP4 * (q11EdgeS002G009082P07LogY ^ 2)) = N3.frac (103364619030494538675496778340748513829496316489228604251717963638359802170121372501424206983284416820850532754401) (1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (103364619030494538675496778340748513829496316489228604251717963638359802170121372501424206983284416820850532754401 : Int) * 1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601 = (103364619030494538675496778340748513829496316489228604251717963638359802170121372501424206983284416820850532754401 : Int) * 1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601 := rfl
  have hBridge19 : (q11EdgeS002G009082P07LogP4 * (q11EdgeS002G009082P07LogY ^ 2)) = q11EdgeS002G009082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 4 q11EdgeS002G009082P07LogP4 q11EdgeS002G009082P07LogP5 q11EdgeS002G009082P07LogP4_exact hBridge19
theorem q11EdgeS002G009082P07LogP6_exact : (q11EdgeS002G009082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P07LogP6 := by
  have hBridge1 : q11EdgeS002G009082P07LogP6 = N3.frac (4142345221072167499996313150141211117078206505450929266511286332387497172555360513048059507430274569136912727934342153189732329645820481) (4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321) := rfl
  have hBridge2 : q11EdgeS002G009082P07LogP5 = N3.frac (103364619030494538675496778340748513829496316489228604251717963638359802170121372501424206983284416820850532754401) (1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601) := rfl
  have hBridge3 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hInt4 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge8 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge10 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge9.trans hBridge8
  have hInt11 : (1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (103364619030494538675496778340748513829496316489228604251717963638359802170121372501424206983284416820850532754401 : Int) * (40075078493252091114081 : Int) * (4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321 : Int) = (4142345221072167499996313150141211117078206505450929266511286332387497172555360513048059507430274569136912727934342153189732329645820481 : Int) * 1018054107872703031706896700409574790500383780647776094716905051676257605304951159760843844403861213045079217991231493317601 * 3995343944961184381530721 := rfl
  have hBridge15 : (q11EdgeS002G009082P07LogP5 * (q11EdgeS002G009082P07LogY ^ 2)) = N3.frac (4142345221072167499996313150141211117078206505450929266511286332387497172555360513048059507430274569136912727934342153189732329645820481) (4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4142345221072167499996313150141211117078206505450929266511286332387497172555360513048059507430274569136912727934342153189732329645820481 : Int) * 4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321 = (4142345221072167499996313150141211117078206505450929266511286332387497172555360513048059507430274569136912727934342153189732329645820481 : Int) * 4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321 := rfl
  have hBridge19 : (q11EdgeS002G009082P07LogP5 * (q11EdgeS002G009082P07LogY ^ 2)) = q11EdgeS002G009082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07LogY ^ 2) 5 q11EdgeS002G009082P07LogP5 q11EdgeS002G009082P07LogP6 q11EdgeS002G009082P07LogP5_exact hBridge19
def q11EdgeS002G009082P07LogPositive : QI := ⟨((541145743739 : Rat) / 1099511627776), ((270572871871 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082P07LogPositive_exact : logPos q11EdgeS002G009082P07LogArgument q11EdgeS002G009082P07LogK = q11EdgeS002G009082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P07LogArgument q11EdgeS002G009082P07LogK q11EdgeS002G009082P07LogDown q11EdgeS002G009082P07LogUp q11EdgeS002G009082P07LogY q11EdgeS002G009082P07LogH0 q11EdgeS002G009082P07LogP6 q11EdgeS002G009082P07LogPositive
    q11EdgeS002G009082P07LogDown_exact q11EdgeS002G009082P07LogUp_exact q11EdgeS002G009082P07LogY_exact q11EdgeS002G009082P07LogH0_exact q11EdgeS002G009082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P07LogDown = N3.frac (899324019535) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P07LogUp = N3.frac (56207751221) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G009082P07LogY = N3.frac (-200187608241) (1998835647311) := rfl
  have hBridge7 : q11EdgeS002G009082P07LogH0 = N3.frac (393269255748292021027812447826256238193312556237484690767563997538656918069961523064830120275980738351110594011070747121491852) (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385) := rfl
  have hBridge8 : q11EdgeS002G009082P07LogP6 = N3.frac (4142345221072167499996313150141211117078206505450929266511286332387497172555360513048059507430274569136912727934342153189732329645820481) (4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (899324019535 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 899324019534 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1998835647311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1998835647310 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-200187608241 : Int) * 1 < (0 : Int) * 1998835647311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200187608240 rfl
  have hBridge16 : q11EdgeS002G009082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G009082P07LogY) = N3.frac (200187608241) (1998835647311) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-200187608241) (1998835647311))
  have hInt18 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-200187608241 : Int) * (393269255748292021027812447826256238193312556237484690767563997538656918069961523064830120275980738351110594011070747121491852 : Int) * (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 : Int) = (-78727631702968720410381852470665835845125235634135866234612131129164539367893891209245897763024942851094051901153031541692389299649552332 : Int) * 1998835647311 * 391950831530990667207155229657686294342647755549393796466008444895359178042406196507924880095486567022355498926624124927276385 := rfl
  have hBridge22 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0) = N3.frac (-78727631702968720410381852470665835845125235634135866234612131129164539367893891209245897763024942851094051901153031541692389299649552332) (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-78727631702968720410381852470665835845125235634135866234612131129164539367893891209245897763024942851094051901153031541692389299649552332 : Int) * (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 : Int) = (-157455263405937440820763704941331671690250471268271732469224262258329078735787782418491795526049885702188103802306063083384778599299104664 : Int) * 1 * 783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) = N3.frac (-157455263405937440820763704941331671690250471268271732469224262258329078735787782418491795526049885702188103802306063083384778599299104664) (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8130216654078695405608930239046787983006307814009485023354813829859658484915053538523967752977571390073466624615798025923034187688084956041571699839342045506831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200187608241 : Int) * (4142345221072167499996313150141211117078206505450929266511286332387497172555360513048059507430274569136912727934342153189732329645820481 : Int) * (8130216654078695405608930239046787983006307814009485023354813829859658484915053538523967752977571390073466624615798025923034187688084956041571699839342045506831 : Int) = (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921 : Int) * 1998835647311 * 4067476315532064488681023699527302662945412582905302623948683617713977001034546134048520851343652970836571512618027812017917017942052322954991520321 := rfl
  have hBridge32 : ((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) = N3.frac (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921) (8130216654078695405608930239046787983006307814009485023354813829859658484915053538523967752977571390073466624615798025923034187688084956041571699839342045506831) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1998835647311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-200187608241 : Int) * (-200187608241 : Int) * (3995343944961184381530721 : Int) = (40075078493252091114081 : Int) * 1998835647311 * 1998835647311 := rfl
  have hBridge37 : (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) = N3.frac (40075078493252091114081) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G009082P07LogY ^ 2) = (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogY) := pow_two q11EdgeS002G009082P07LogY
  have hBridge39 : (q11EdgeS002G009082P07LogY ^ 2) = N3.frac (40075078493252091114081) (3995343944961184381530721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3995343944961184381530721 - (40075078493252091114081 : Int) * 1) * (3995343944961184381530721 : Int) = (3955268866467932290416640 : Int) * 1 * 3995343944961184381530721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2)) = N3.frac (3955268866467932290416640) (3995343944961184381530721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8130216654078695405608930239046787983006307814009485023354813829859658484915053538523967752977571390073466624615798025923034187688084956041571699839342045506831 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3995343944961184381530721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8048666961469561474310440723272433174990950066858599635742127434963400643175910840657950155395516116839721642614940727921082574745933977840255212161955046359040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3955268866467932290416640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921 : Int) * 3995343944961184381530721 * (8048666961469561474310440723272433174990950066858599635742127434963400643175910840657950155395516116839721642614940727921082574745933977840255212161955046359040 : Int) = (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921 : Int) * 8130216654078695405608930239046787983006307814009485023354813829859658484915053538523967752977571390073466624615798025923034187688084956041571699839342045506831 * (3955268866467932290416640 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))) = N3.frac (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921) (8048666961469561474310440723272433174990950066858599635742127434963400643175910840657950155395516116839721642614940727921082574745933977840255212161955046359040) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8048666961469561474310440723272433174990950066858599635742127434963400643175910840657950155395516116839721642614940727921082574745933977840255212161955046359040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921 : Int) * (4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520 : Int) = (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921 : Int) * 1 * 8048666961469561474310440723272433174990950066858599635742127434963400643175910840657950155395516116839721642614940727921082574745933977840255212161955046359040 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2)))) = N3.frac (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921) (4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G009082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G009082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G009082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G009082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((56207751221 : Int) * 1099511627776 - (899324019535 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G009082P07LogUp - q11EdgeS002G009082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (899324019535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (899324019535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (899324019535 : Int) = (1 : Int) * 1099511627776 * (899324019535 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G009082P07LogUp - q11EdgeS002G009082P07LogDown) / q11EdgeS002G009082P07LogDown) = N3.frac (1) (899324019535) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-157455263405937440820763704941331671690250471268271732469224262258329078735787782418491795526049885702188103802306063083384778599299104664 : Int) * 4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520 - (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921 : Int) * 783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735) * (309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040 : Int) = (-62277790121165040082616236539892678857732643510592611146169510350746344989341913361230371678540678176749845897390742504177159520197859150236515575115193000882813 : Int) * 783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 * 4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) = N3.frac (-62277790121165040082616236539892678857732643510592611146169510350746344989341913361230371678540678176749845897390742504177159520197859150236515575115193000882813) (309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G009082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62277790121165040082616236539892678857732643510592611146169510350746344989341913361230371678540678176749845897390742504177159520197859150236515575115193000882813 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040) * (29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 : Int) = (14544513332916868907654287198378319791805870875859355049363784049467039445345676890576865842100116349458947505812295355936233082984557437604775398122185663038768827731108993043 : Int) * 309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) + ((q11EdgeS002G009082P07LogK : Rat) * L2.lo)) = N3.frac (14544513332916868907654287198378319791805870875859355049363784049467039445345676890576865842100116349458947505812295355936233082984557437604775398122185663038768827731108993043) (29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-157455263405937440820763704941331671690250471268271732469224262258329078735787782418491795526049885702188103802306063083384778599299104664 : Int) * 4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520 + (829246182314973605477994305844825384934925988472108259053762869112965994186007687270585705478707234069445354671926704132798544150789780733442183921 : Int) * 783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735) * (309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040 : Int) = (-62277790121037336170539730604649067734632540401312632543944805678852065507498516598125726494701007978106124983344047919557682807761408174437293948882242904558979 : Int) * 783445294057332439444113904003680249098959203697233841592781774160807736302237887604915495447023951683635139504959098441001423811679050735 * 4024333480734780737155220361636216587495475033429299817871063717481700321587955420328975077697758058419860821307470363960541287372966988920127606080977523179520 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) = N3.frac (-62277790121037336170539730604649067734632540401312632543944805678852065507498516598125726494701007978106124983344047919557682807761408174437293948882242904558979) (309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (899324019535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (61974735603315623352190393569197735447430315514811217195214381249218184952454513473066216196545474099665856648135043604992335825543691629369965133647053856964608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62277790121037336170539730604649067734632540401312632543944805678852065507498516598125726494701007978106124983344047919557682807761408174437293948882242904558979 : Int) * 899324019535 + (1 : Int) * 309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040) * (61974735603315623352190393569197735447430315514811217195214381249218184952454513473066216196545474099665856648135043604992335825543691629369965133647053856964608 : Int) = (-12455558024138554657264552155332888216752664826328013085479796148679357643816543725183173511187236765990994370917566892070098927860188282935881759412183113774567 : Int) * 309873678016578116760951967845988677237151577574056085976071906246090924762272567365331080982727370498329283240675218024961679127718458146849825668235269284823040 * 899324019535 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) + ((q11EdgeS002G009082P07LogUp - q11EdgeS002G009082P07LogDown) / q11EdgeS002G009082P07LogDown)) = N3.frac (-12455558024138554657264552155332888216752664826328013085479796148679357643816543725183173511187236765990994370917566892070098927860188282935881759412183113774567) (61974735603315623352190393569197735447430315514811217195214381249218184952454513473066216196545474099665856648135043604992335825543691629369965133647053856964608) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G009082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (61974735603315623352190393569197735447430315514811217195214381249218184952454513473066216196545474099665856648135043604992335825543691629369965133647053856964608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12455558024138554657264552155332888216752664826328013085479796148679357643816543725183173511187236765990994370917566892070098927860188282935881759412183113774567 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 61974735603315623352190393569197735447430315514811217195214381249218184952454513473066216196545474099665856648135043604992335825543691629369965133647053856964608) * (29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 : Int) = (14544513332961907779095494077159144061170253748135521430818984357782661093775096087808215314848564427057538845284649807528201062810301394512245000438278715917799801706122274797 : Int) * 61974735603315623352190393569197735447430315514811217195214381249218184952454513473066216196545474099665856648135043604992335825543691629369965133647053856964608 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) + ((q11EdgeS002G009082P07LogUp - q11EdgeS002G009082P07LogDown) / q11EdgeS002G009082P07LogDown)) + ((q11EdgeS002G009082P07LogK : Rat) * L2.hi)) = N3.frac (14544513332961907779095494077159144061170253748135521430818984357782661093775096087808215314848564427057538845284649807528201062810301394512245000438278715917799801706122274797) (29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (541145743739 : Int) * 29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 ≤ (14544513332916868907654287198378319791805870875859355049363784049467039445345676890576865842100116349458947505812295355936233082984557437604775398122185663038768827731108993043 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17934040847938188012495613103929503464635692979939666873032842542212368190534721148359680109336602168735441242946989673148808069687162567166287833107332917598977774381189562368 rfl
  have hInt115 : (14544513332916868907654287198378319791805870875859355049363784049467039445345676890576865842100116349458947505812295355936233082984557437604775398122185663038768827731108993043 : Int) * 1099511627776 < ((541145743739 : Int)+1) * 29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11617815957536867373184773233921894739896127085945503679799942706171242035359497998877247016854286283635134017279757651314242689410743368774438033995792586401022225618810437631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) + ((q11EdgeS002G009082P07LogK : Rat) * L2.lo))) = N3.frac (541145743739) 1099511627776 := root129_rdn_cert (541145743739 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((541145743742 : Int)-1) * 29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 < (14544513332961907779095494077159144061170253748135521430818984357782661093775096087808215314848564427057538845284649807528201062810301394512245000438278715917799801706122274797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8351090088503451611407247172065207829634053130984356383613499479420243132850534092651324235199950051858934743618003089696773441018452151091688350609671322388524346941449961471 rfl
  have hInt119 : (14544513332961907779095494077159144061170253748135521430818984357782661093775096087808215314848564427057538845284649807528201062810301394512245000438278715917799801706122274797 : Int) * 1099511627776 ≤ (541145743742 : Int) * 29551856805475055385680386337851398204531820065885170552832785248383610225894219147236927126190888452370575260226747324463050759097905935940725867103125504000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21200766716971603774273139165786190374897766934900814169219285768963367093043685054585602890990938400511640516608744234766277318079453784849037516493454181611475653058550038528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) + ((q11EdgeS002G009082P07LogUp - q11EdgeS002G009082P07LogDown) / q11EdgeS002G009082P07LogDown)) + ((q11EdgeS002G009082P07LogK : Rat) * L2.hi))) = N3.frac (541145743742) 1099511627776 := root129_rup_cert (541145743742 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G009082P07LogPositive.lo = N3.frac (541145743739) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G009082P07LogPositive.hi = N3.frac (270572871871) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (541145743739 : Int) * 1099511627776 = (541145743739 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) + ((q11EdgeS002G009082P07LogK : Rat) * L2.lo))) = q11EdgeS002G009082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (541145743742 : Int) * 549755813888 = (270572871871 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G009082P07LogY * q11EdgeS002G009082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS002G009082P07LogY) * q11EdgeS002G009082P07LogP6) / ((1 : Rat) - (q11EdgeS002G009082P07LogY ^ 2))))) + ((q11EdgeS002G009082P07LogUp - q11EdgeS002G009082P07LogDown) / q11EdgeS002G009082P07LogDown)) + ((q11EdgeS002G009082P07LogK : Rat) * L2.hi))) = q11EdgeS002G009082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G009082P07LogValue : QI := ⟨((541145743739 : Rat) / 1099511627776), ((270572871871 : Rat) / 549755813888)⟩
theorem q11EdgeS002G009082P07LogValue_exact : logI q11EdgeS002G009082P07LogArgument = q11EdgeS002G009082P07LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P07LogArgument q11EdgeS002G009082P07LogK q11EdgeS002G009082P07LogPositive q11EdgeS002G009082P07LogValue q11EdgeS002G009082P07LogK_exact q11EdgeS002G009082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P07LogArgument = N3.frac (2519780064104800616976370835753745942089) (1540338865490783714226084541234500390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1540338865490783714226084541234500390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1540338865490783714226084541234500390624 rfl
  have hInt7 : (0 : Int) * 1540338865490783714226084541234500390625 < (2519780064104800616976370835753745942089 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2519780064104800616976370835753745942088 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P07LogPositive.lo = N3.frac (541145743739) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082P07LogPositive.hi = N3.frac (270572871871) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G009082P07LogValue.lo = N3.frac (541145743739) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082P07LogValue.hi = N3.frac (270572871871) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (541145743739 : Int) * 1099511627776 = (541145743739 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082P07LogPositive.lo = q11EdgeS002G009082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (270572871871 : Int) * 549755813888 = (270572871871 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G009082P07LogPositive.hi = q11EdgeS002G009082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P07AtanMagnitude : Rat := ((49819220481864186467 : Rat) / 6150230457812500000)
def q11EdgeS002G009082P07AtanReduced : Rat := ((6150230457812500000 : Rat) / 49819220481864186467)
def q11EdgeS002G009082P07AtanRatio : Rat := ((6150230457812500000 : Rat) / 49819220481864186467)
def q11EdgeS002G009082P07AtanDown : Rat := ((135735762953 : Rat) / 1099511627776)
def q11EdgeS002G009082P07AtanUp : Rat := ((67867881477 : Rat) / 549755813888)
def q11EdgeS002G009082P07AtanIndex : Nat := 0
theorem q11EdgeS002G009082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P07AtanArgument = q11EdgeS002G009082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P07AtanArgument = N3.frac (49819220481864186467) (6150230457812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6150230457812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150230457812499999 rfl
  have hInt5 : (0 : Int) * 6150230457812500000 ≤ (49819220481864186467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49819220481864186467 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P07AtanMagnitude = N3.frac (49819220481864186467) (6150230457812500000) := rfl
  have hInt8 : (6150230457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6150230457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49819220481864186467 : Int) * 6150230457812500000 = (49819220481864186467 : Int) * 6150230457812500000 := rfl
  have hBridge11 : q11EdgeS002G009082P07AtanArgument = q11EdgeS002G009082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P07AtanMagnitude = q11EdgeS002G009082P07AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P07AtanMagnitude = N3.frac (49819220481864186467) (6150230457812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (6150230457812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150230457812499999 rfl
  have hInt5 : (1 : Int) * 6150230457812500000 < (49819220481864186467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43668990024051686466 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (6150230457812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 6150230457812500000 * (49819220481864186467 : Int) = (6150230457812500000 : Int) * 1 * (49819220481864186467 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P07AtanMagnitude) = N3.frac (6150230457812500000) (49819220481864186467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P07AtanReduced = N3.frac (6150230457812500000) (49819220481864186467) := rfl
  have hInt14 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (6150230457812500000 : Int) * 49819220481864186467 = (6150230457812500000 : Int) * 49819220481864186467 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P07AtanMagnitude) = q11EdgeS002G009082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P07AtanIndex_exact : atIdx q11EdgeS002G009082P07AtanReduced = q11EdgeS002G009082P07AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P07AtanReduced = N3.frac (6150230457812500000) (49819220481864186467) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (49819220481864186467 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49819220481864186466 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (6150230457812500000 : Int) * 8 < (1 : Int) * 49819220481864186467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 617376819364186466 rfl
  have hBridge13 : q11EdgeS002G009082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082P07AtanIndex]
theorem q11EdgeS002G009082P07AtanRatio_exact : (q11EdgeS002G009082P07AtanReduced - (q11EdgeS002G009082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P07AtanReduced * ((q11EdgeS002G009082P07AtanIndex : Rat) / 4)) = q11EdgeS002G009082P07AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P07AtanReduced = N3.frac (6150230457812500000) (49819220481864186467) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((6150230457812500000 : Int) * 1 - (0 : Int) * 49819220481864186467) * (49819220481864186467 : Int) = (6150230457812500000 : Int) * 49819220481864186467 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082P07AtanReduced - ((q11EdgeS002G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (6150230457812500000) (49819220481864186467) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6150230457812500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 49819220481864186467 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082P07AtanReduced * ((q11EdgeS002G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P07AtanReduced * ((q11EdgeS002G009082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (6150230457812500000 : Int) * 1 * (49819220481864186467 : Int) = (6150230457812500000 : Int) * 49819220481864186467 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P07AtanReduced - ((q11EdgeS002G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P07AtanReduced * ((q11EdgeS002G009082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (6150230457812500000) (49819220481864186467) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P07AtanRatio = N3.frac (6150230457812500000) (49819220481864186467) := rfl
  have hInt35 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49819220481864186467 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (6150230457812500000 : Int) * 49819220481864186467 = (6150230457812500000 : Int) * 49819220481864186467 := rfl
  have hBridge38 : ((q11EdgeS002G009082P07AtanReduced - ((q11EdgeS002G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P07AtanReduced * ((q11EdgeS002G009082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P07AtanDown_exact : rdn q11EdgeS002G009082P07AtanRatio = q11EdgeS002G009082P07AtanDown := by
  have hBridge1 : q11EdgeS002G009082P07AtanRatio = N3.frac (6150230457812500000) (49819220481864186467) := rfl
  have hInt2 : 0 < (49819220481864186467 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (135735762953 : Int) * 49819220481864186467 ≤ (6150230457812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37395921375097442949 rfl
  have hInt4 : (6150230457812500000 : Int) * 1099511627776 < ((135735762953 : Int)+1) * 49819220481864186467 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12423299106766743517 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P07AtanRatio) = N3.frac (135735762953) 1099511627776 := root129_rdn_cert (135735762953 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135735762953 : Int) * 1099511627776 = (135735762953 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P07AtanRatio) = q11EdgeS002G009082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P07AtanUp_exact : rup q11EdgeS002G009082P07AtanRatio = q11EdgeS002G009082P07AtanUp := by
  have hBridge1 : q11EdgeS002G009082P07AtanRatio = N3.frac (6150230457812500000) (49819220481864186467) := rfl
  have hInt2 : 0 < (49819220481864186467 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((135735762954 : Int)-1) * 49819220481864186467 < (6150230457812500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37395921375097442948 rfl
  have hInt4 : (6150230457812500000 : Int) * 1099511627776 ≤ (135735762954 : Int) * 49819220481864186467 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12423299106766743518 rfl
  have hBridge5 : (rup q11EdgeS002G009082P07AtanRatio) = N3.frac (135735762954) 1099511627776 := root129_rup_cert (135735762954 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P07AtanUp = N3.frac (67867881477) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (135735762954 : Int) * 549755813888 = (67867881477 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P07AtanRatio) = q11EdgeS002G009082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P07AtanH0 : Rat := ((1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539 : Rat) / (495 * 2 ^ 400))
def q11EdgeS002G009082P07AtanH1 : Rat := ((349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309 : Rat) / (495 * 2 ^ 320))
def q11EdgeS002G009082P07AtanH2 : Rat := ((173036025201921147503891729849572111426949828335998607751841561661775402659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS002G009082P07AtanH3 : Rat := ((142994988945367198708499805220278991921031670976159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G009082P07AtanH4 : Rat := ((13132366239661023856246055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G009082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P07AtanP1 : Rat := ((18424197344433007280209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G009082P07AtanP2 : Rat := ((339451047786612277500106138434505995443083681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G009082P07AtanP3 : Rat := ((6254113093195103776841422747145449803906889540813257076569802169329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G009082P07AtanP4 : Rat := ((115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G009082P07AtanP5 : Rat := ((2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G009082P07AtanP6 : Rat := ((39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G009082P07AtanH6_exact : hsum (-q11EdgeS002G009082P07AtanDown ^ 2) 6 0 = q11EdgeS002G009082P07AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge8 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (-18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P07AtanH5_exact : hsum (-q11EdgeS002G009082P07AtanDown ^ 2) 5 1 = q11EdgeS002G009082P07AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge8 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (-18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-18424197344433007280209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH6)) = q11EdgeS002G009082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P07AtanDown ^ 2) 5 0 q11EdgeS002G009082P07AtanH6 q11EdgeS002G009082P07AtanH5 q11EdgeS002G009082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c41b86c1f8d93d9a : q11EdgeS002G009082P07AtanH4 = N3.frac (13132366239661023856246055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanH4_exact : hsum (-q11EdgeS002G009082P07AtanDown ^ 2) 4 2 = q11EdgeS002G009082P07AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge8 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (-18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P07AtanH4 = N3.frac (13132366239661023856246055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c41b86c1f8d93d9a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-18424197344433007280209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-18424197344433007280209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH5) = N3.frac (-18424197344433007280209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-18424197344433007280209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13132366239661023856246055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH5)) = N3.frac (13132366239661023856246055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13132366239661023856246055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13132366239661023856246055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH5)) = q11EdgeS002G009082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P07AtanDown ^ 2) 4 1 q11EdgeS002G009082P07AtanH5 q11EdgeS002G009082P07AtanH4 q11EdgeS002G009082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7cfaa14f65d45a8b : q11EdgeS002G009082P07AtanH3 = N3.frac (142994988945367198708499805220278991921031670976159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanH3_exact : hsum (-q11EdgeS002G009082P07AtanDown ^ 2) 3 3 = q11EdgeS002G009082P07AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge8 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (-18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P07AtanH3 = N3.frac (142994988945367198708499805220278991921031670976159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7cfaa14f65d45a8b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P07AtanH4 = N3.frac (13132366239661023856246055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c41b86c1f8d93d9a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18424197344433007280209 : Int) * (13132366239661023856246055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-241953307198884313380713316947575289272235825495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH4) = N3.frac (-241953307198884313380713316947575289272235825495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-241953307198884313380713316947575289272235825495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (142994988945367198708499805220278991921031670976159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH4)) = N3.frac (142994988945367198708499805220278991921031670976159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (142994988945367198708499805220278991921031670976159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (142994988945367198708499805220278991921031670976159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH4)) = q11EdgeS002G009082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P07AtanDown ^ 2) 3 2 q11EdgeS002G009082P07AtanH4 q11EdgeS002G009082P07AtanH3 q11EdgeS002G009082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9f452a2c35777e7b : q11EdgeS002G009082P07AtanH2 = N3.frac (173036025201921147503891729849572111426949828335998607751841561661775402659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanH2_exact : hsum (-q11EdgeS002G009082P07AtanDown ^ 2) 2 4 = q11EdgeS002G009082P07AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge8 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (-18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P07AtanH2 = N3.frac (173036025201921147503891729849572111426949828335998607751841561661775402659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f452a2c35777e7b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P07AtanH3 = N3.frac (142994988945367198708499805220278991921031670976159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7cfaa14f65d45a8b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-18424197344433007280209 : Int) * (142994988945367198708499805220278991921031670976159 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-376366842227780224970944544795364327994215490937533820439490453238791033 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH3) = N3.frac (-376366842227780224970944544795364327994215490937533820439490453238791033) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-376366842227780224970944544795364327994215490937533820439490453238791033 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173036025201921147503891729849572111426949828335998607751841561661775402659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH3)) = N3.frac (173036025201921147503891729849572111426949828335998607751841561661775402659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173036025201921147503891729849572111426949828335998607751841561661775402659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173036025201921147503891729849572111426949828335998607751841561661775402659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH3)) = q11EdgeS002G009082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P07AtanDown ^ 2) 2 3 q11EdgeS002G009082P07AtanH3 q11EdgeS002G009082P07AtanH2 q11EdgeS002G009082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_01b54faa7e8b64d5 : q11EdgeS002G009082P07AtanH1 = N3.frac (349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanH1_exact : hsum (-q11EdgeS002G009082P07AtanDown ^ 2) 1 5 = q11EdgeS002G009082P07AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge8 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (-18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P07AtanH1 = N3.frac (349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01b54faa7e8b64d5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P07AtanH2 = N3.frac (173036025201921147503891729849572111426949828335998607751841561661775402659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9f452a2c35777e7b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-18424197344433007280209 : Int) * (173036025201921147503891729849572111426949828335998607751841561661775402659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-3188049876016478528189494094880392482073852477920762523681647308826330138620730871159589416675731 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH2) = N3.frac (-3188049876016478528189494094880392482073852477920762523681647308826330138620730871159589416675731) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-3188049876016478528189494094880392482073852477920762523681647308826330138620730871159589416675731 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH2)) = N3.frac (349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH2)) = q11EdgeS002G009082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P07AtanDown ^ 2) 1 4 q11EdgeS002G009082P07AtanH2 q11EdgeS002G009082P07AtanH1 q11EdgeS002G009082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8f4805020866e18a : q11EdgeS002G009082P07AtanH0 = N3.frac (1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanH0_exact : hsum (-q11EdgeS002G009082P07AtanDown ^ 2) 0 6 = q11EdgeS002G009082P07AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge8 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (-18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P07AtanH0 = N3.frac (1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f4805020866e18a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P07AtanH1 = N3.frac (349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_01b54faa7e8b64d5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-18424197344433007280209 : Int) * (349249811050933685066989087423095706427372393710926944517580217981839924615184959882629154927859309 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-6434647441308341959928024753518462421330755785399004555350015226257808233102548820649513458379090018722955744992692115581 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH1) = N3.frac (-6434647441308341959928024753518462421330755785399004555350015226257808233102548820649513458379090018722955744992692115581) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-6434647441308341959928024753518462421330755785399004555350015226257808233102548820649513458379090018722955744992692115581 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH1)) = N3.frac (1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P07AtanDown ^ 2)) * q11EdgeS002G009082P07AtanH1)) = q11EdgeS002G009082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P07AtanDown ^ 2) 0 5 q11EdgeS002G009082P07AtanH1 q11EdgeS002G009082P07AtanH0 q11EdgeS002G009082P07AtanH1_exact hBridge33
theorem q11EdgeS002G009082P07AtanP0_exact : (q11EdgeS002G009082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P07AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_491bdd1101a43303 : q11EdgeS002G009082P07AtanP1 = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanP1_exact : (q11EdgeS002G009082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P07AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P07AtanP1 = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_491bdd1101a43303
  have hBridge2 : q11EdgeS002G009082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge10 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (18424197344433007280209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P07AtanP0 * (q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18424197344433007280209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (18424197344433007280209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P07AtanP0 * (q11EdgeS002G009082P07AtanDown ^ 2)) = q11EdgeS002G009082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07AtanDown ^ 2) 0 q11EdgeS002G009082P07AtanP0 q11EdgeS002G009082P07AtanP1 q11EdgeS002G009082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1b4becc91f567b2 : q11EdgeS002G009082P07AtanP2 = N3.frac (339451047786612277500106138434505995443083681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanP2_exact : (q11EdgeS002G009082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P07AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P07AtanP2 = N3.frac (339451047786612277500106138434505995443083681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1b4becc91f567b2
  have hBridge2 : q11EdgeS002G009082P07AtanP1 = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_491bdd1101a43303
  have hBridge3 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge10 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18424197344433007280209 : Int) * (18424197344433007280209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (339451047786612277500106138434505995443083681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P07AtanP1 * (q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (339451047786612277500106138434505995443083681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (339451047786612277500106138434505995443083681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (339451047786612277500106138434505995443083681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P07AtanP1 * (q11EdgeS002G009082P07AtanDown ^ 2)) = q11EdgeS002G009082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07AtanDown ^ 2) 1 q11EdgeS002G009082P07AtanP1 q11EdgeS002G009082P07AtanP2 q11EdgeS002G009082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba541330e6cf4056 : q11EdgeS002G009082P07AtanP3 = N3.frac (6254113093195103776841422747145449803906889540813257076569802169329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanP3_exact : (q11EdgeS002G009082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P07AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P07AtanP3 = N3.frac (6254113093195103776841422747145449803906889540813257076569802169329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba541330e6cf4056
  have hBridge2 : q11EdgeS002G009082P07AtanP2 = N3.frac (339451047786612277500106138434505995443083681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a1b4becc91f567b2
  have hBridge3 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge10 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (339451047786612277500106138434505995443083681 : Int) * (18424197344433007280209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6254113093195103776841422747145449803906889540813257076569802169329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P07AtanP2 * (q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (6254113093195103776841422747145449803906889540813257076569802169329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6254113093195103776841422747145449803906889540813257076569802169329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6254113093195103776841422747145449803906889540813257076569802169329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P07AtanP2 * (q11EdgeS002G009082P07AtanDown ^ 2)) = q11EdgeS002G009082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07AtanDown ^ 2) 2 q11EdgeS002G009082P07AtanP2 q11EdgeS002G009082P07AtanP3 q11EdgeS002G009082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d243404b266557d7 : q11EdgeS002G009082P07AtanP4 = N3.frac (115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanP4_exact : (q11EdgeS002G009082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P07AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P07AtanP4 = N3.frac (115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d243404b266557d7
  have hBridge2 : q11EdgeS002G009082P07AtanP3 = N3.frac (6254113093195103776841422747145449803906889540813257076569802169329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba541330e6cf4056
  have hBridge3 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge10 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6254113093195103776841422747145449803906889540813257076569802169329 : Int) * (18424197344433007280209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P07AtanP3 * (q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P07AtanP3 * (q11EdgeS002G009082P07AtanDown ^ 2)) = q11EdgeS002G009082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07AtanDown ^ 2) 3 q11EdgeS002G009082P07AtanP3 q11EdgeS002G009082P07AtanP4 q11EdgeS002G009082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_63f7959c799a103f : q11EdgeS002G009082P07AtanP5 = N3.frac (2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanP5_exact : (q11EdgeS002G009082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P07AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P07AtanP5 = N3.frac (2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63f7959c799a103f
  have hBridge2 : q11EdgeS002G009082P07AtanP4 = N3.frac (115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d243404b266557d7
  have hBridge3 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge10 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115227013843428931979690017719343988003258071439272645252471091107453012558658338368509761 : Int) * (18424197344433007280209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P07AtanP4 * (q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P07AtanP4 * (q11EdgeS002G009082P07AtanDown ^ 2)) = q11EdgeS002G009082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07AtanDown ^ 2) 4 q11EdgeS002G009082P07AtanP4 q11EdgeS002G009082P07AtanP5 q11EdgeS002G009082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_047d85524cc83245 : q11EdgeS002G009082P07AtanP6 = N3.frac (39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanP6_exact : (q11EdgeS002G009082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P07AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P07AtanP6 = N3.frac (39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_047d85524cc83245
  have hBridge2 : q11EdgeS002G009082P07AtanP5 = N3.frac (2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_63f7959c799a103f
  have hBridge3 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (135735762953 : Int) * (135735762953 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (18424197344433007280209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P07AtanDown ^ 2) = (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanDown) := pow_two q11EdgeS002G009082P07AtanDown
  have hBridge10 : (q11EdgeS002G009082P07AtanDown ^ 2) = N3.frac (18424197344433007280209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2122965242461048696303909440011157677791555380490995630097078156448703215884868476709838999025302425983078620049 : Int) * (18424197344433007280209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P07AtanP5 * (q11EdgeS002G009082P07AtanDown ^ 2)) = N3.frac (39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P07AtanP5 * (q11EdgeS002G009082P07AtanDown ^ 2)) = q11EdgeS002G009082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P07AtanDown ^ 2) 5 q11EdgeS002G009082P07AtanP5 q11EdgeS002G009082P07AtanP6 q11EdgeS002G009082P07AtanP5_exact hBridge19
def q11EdgeS002G009082P07AtanSeries : QI := ⟨((2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Rat) / (6435 * 2 ^ 520)), ((2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G009082P07AtanShifted : QI := ⟨((2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Rat) / (6435 * 2 ^ 520)), ((2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS002G009082P07AtanPositive : QI := ⟨((610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901 : Rat) / (122737884521484375 * 2 ^ 520)), ((610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS002G009082P07AtanValue : QI := ⟨((1592056369769 : Rat) / 1099511627776), ((1592056369771 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5c38fb83a3298bc4 : q11EdgeS002G009082P07AtanSeries.lo = N3.frac (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb2dc207a982f213 : q11EdgeS002G009082P07AtanSeries.hi = N3.frac (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanSeries_exact : atser q11EdgeS002G009082P07AtanRatio = q11EdgeS002G009082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P07AtanRatio q11EdgeS002G009082P07AtanDown q11EdgeS002G009082P07AtanUp q11EdgeS002G009082P07AtanH0 q11EdgeS002G009082P07AtanP6 q11EdgeS002G009082P07AtanSeries
    q11EdgeS002G009082P07AtanDown_exact q11EdgeS002G009082P07AtanUp_exact q11EdgeS002G009082P07AtanH0_exact q11EdgeS002G009082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P07AtanDown = N3.frac (135735762953) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G009082P07AtanUp = N3.frac (67867881477) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G009082P07AtanH0 = N3.frac (1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8f4805020866e18a
  have hBridge7 : q11EdgeS002G009082P07AtanP6 = N3.frac (39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_047d85524cc83245
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (135735762953 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135735762953 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (135735762953 : Int) * (1271779042211711409919751965387972415371873611665066634295826366261362764665233842521024936415289136542049114381517317105539 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (172625898602242240777312865526457684450219489896445460303727827728099693067340905248747172687867583802627628706573217759101973787296667 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanH0) = N3.frac (172625898602242240777312865526457684450219489896445460303727827728099693067340905248747172687867583802627628706573217759101973787296667) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (135735762953 : Int) * (39113930582474428819513449859078559675045454055545080860884399989005454297511809172122080208887403791432418905898593356180034388310241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (5309159209702846286429549250867138631056634461183719590938222086843280150751138067505333855210793364901464264930447081250593845323067226598301673 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanP6) = N3.frac (5309159209702846286429549250867138631056634461183719590938222086843280150751138067505333855210793364901464264930447081250593845323067226598301673) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5309159209702846286429549250867138631056634461183719590938222086843280150751138067505333855210793364901464264930447081250593845323067226598301673 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (5309159209702846286429549250867138631056634461183719590938222086843280150751138067505333855210793364901464264930447081250593845323067226598301673 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanP6) / (13 : Rat)) = N3.frac (5309159209702846286429549250867138631056634461183719590938222086843280150751138067505333855210793364901464264930447081250593845323067226598301673) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((172625898602242240777312865526457684450219489896445460303727827728099693067340905248747172687867583802627628706573217759101973787296667 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (5309159209702846286429549250867138631056634461183719590938222086843280150751138067505333855210793364901464264930447081250593845323067226598301673 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanH0) - ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanP6) / (13 : Rat))) = N3.frac (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((172625898602242240777312865526457684450219489896445460303727827728099693067340905248747172687867583802627628706573217759101973787296667 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (5309159209702846286429549250867138631056634461183719590938222086843280150751138067505333855210793364901464264930447081250593845323067226598301673 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2712994777410186440674715096783986251652279208061903029367929553653554032035235536438755127069046406772128019297372323500434645961229393103519635718120057828231 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanH0) + ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanP6) / (13 : Rat))) = N3.frac (2712994777410186440674715096783986251652279208061903029367929553653554032035235536438755127069046406772128019297372323500434645961229393103519635718120057828231) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((67867881477 : Int) * 1099511627776 - (135735762953 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G009082P07AtanUp - q11EdgeS002G009082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2712994777410186440674715096783986251652279208061903029367929553653554032035235536438755127069046406772128019297372323500434645961229393103519635718120057828231 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanH0) + ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P07AtanUp - q11EdgeS002G009082P07AtanDown)) = N3.frac (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082P07AtanSeries.lo = N3.frac (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c38fb83a3298bc4
  have hBridge52 : q11EdgeS002G009082P07AtanSeries.hi = N3.frac (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb2dc207a982f213
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanH0) - ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanP6) / (13 : Rat))) = q11EdgeS002G009082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanH0) + ((q11EdgeS002G009082P07AtanDown * q11EdgeS002G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P07AtanUp - q11EdgeS002G009082P07AtanDown)) = q11EdgeS002G009082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d104321b61bae6d9 : q11EdgeS002G009082P07AtanShifted.lo = N3.frac (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_966d87e936805357 : q11EdgeS002G009082P07AtanShifted.hi = N3.frac (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanShifted_exact : atanS q11EdgeS002G009082P07AtanReduced = q11EdgeS002G009082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P07AtanReduced q11EdgeS002G009082P07AtanRatio q11EdgeS002G009082P07AtanIndex q11EdgeS002G009082P07AtanSeries q11EdgeS002G009082P07AtanShifted
    q11EdgeS002G009082P07AtanIndex_exact q11EdgeS002G009082P07AtanRatio_exact q11EdgeS002G009082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P07AtanSeries.lo = N3.frac (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c38fb83a3298bc4
  have hBridge5 : q11EdgeS002G009082P07AtanSeries.hi = N3.frac (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bb2dc207a982f213
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082P07AtanSeries.lo) = N3.frac (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082P07AtanSeries.hi) = N3.frac (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082P07AtanShifted.lo = N3.frac (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d104321b61bae6d9
  have hBridge17 : q11EdgeS002G009082P07AtanShifted.hi = N3.frac (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_966d87e936805357
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082P07AtanSeries.lo) = q11EdgeS002G009082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082P07AtanSeries.hi) = q11EdgeS002G009082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_56ce36755170fcc8 : q11EdgeS002G009082P07AtanPositive.lo = N3.frac (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b67d8a320e15067e : q11EdgeS002G009082P07AtanPositive.hi = N3.frac (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P07AtanPositive_exact : atanP q11EdgeS002G009082P07AtanMagnitude = q11EdgeS002G009082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P07AtanMagnitude q11EdgeS002G009082P07AtanReduced q11EdgeS002G009082P07AtanShifted q11EdgeS002G009082P07AtanPositive
    q11EdgeS002G009082P07AtanReduced_exact q11EdgeS002G009082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P07AtanMagnitude = N3.frac (49819220481864186467) (6150230457812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150230457812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150230457812499999 rfl
  have hInt7 : (1 : Int) * 6150230457812500000 < (49819220481864186467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 43668990024051686466 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P07AtanShifted.lo = N3.frac (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d104321b61bae6d9
  have hBridge24 : q11EdgeS002G009082P07AtanShifted.hi = N3.frac (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_966d87e936805357
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2712994777430274892595998506792926829825998233239395258415978643009332707070424803578060318834520576545341590131785809802200897579561600827015855834066035110791 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P07AtanShifted.hi) = N3.frac (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (2712994777404930373057109278960420997893920740817156961251357671258525192169260689089511500382216126255469333866119873878153503350791305196649799163787739171961 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P07AtanShifted.lo) = N3.frac (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P07AtanPositive.lo = N3.frac (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56ce36755170fcc8
  have hBridge46 : q11EdgeS002G009082P07AtanPositive.hi = N3.frac (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b67d8a320e15067e
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P07AtanShifted.hi) = q11EdgeS002G009082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P07AtanShifted.lo) = q11EdgeS002G009082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P07AtanValue_exact : atanI q11EdgeS002G009082P07AtanArgument = q11EdgeS002G009082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P07AtanArgument q11EdgeS002G009082P07AtanMagnitude q11EdgeS002G009082P07AtanPositive q11EdgeS002G009082P07AtanValue
    q11EdgeS002G009082P07AtanMagnitude_exact q11EdgeS002G009082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P07AtanArgument = N3.frac (49819220481864186467) (6150230457812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6150230457812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6150230457812499999 rfl
  have hInt7 : (0 : Int) * 6150230457812500000 ≤ (49819220481864186467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49819220481864186467 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P07AtanPositive.lo = N3.frac (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56ce36755170fcc8
  have hBridge10 : q11EdgeS002G009082P07AtanPositive.hi = N3.frac (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b67d8a320e15067e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1592056369769 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 201034298705939718669181547740946818774400842609738113510830767331960257636960566519495200265460181837493836113479259083761079865266067387296870342055486308587535535676850176 rfl
  have hInt13 : (610007244874709036800551730487756436797415547480825891262396517913451421195904332776235290718928546248592772522116381494324817154045402556683353579995343864785470777049874901 : Int) * 1099511627776 < ((1592056369769 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 220251072530293740001515966240765192115880988716004324895668831742012161960321048693981660616883683187825280133737722055125181052189382698666511158697204891412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P07AtanPositive.lo) = N3.frac (1592056369769) 1099511627776 := root129_rdn_cert (1592056369769 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1592056369771 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 311262028185953300703274236110301805523681365983907753097652665878318057099144254984572120366420281738996221676919971755552205975372597448576643168296500323696921888300204031 rfl
  have hInt17 : (610007244875192445149576057960249742303584844156078046767528106127216812367832691719949360932536605979664128999564026416147262997518469724614686295072243153843484400862232107 : Int) * 1099511627776 ≤ (1592056369771 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 110023343050280157967423277871410205366600465341834685308846933195654362498137360228904740515923583286322894570297009383334054942082852637386738332456190876303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS002G009082P07AtanPositive.hi) = N3.frac (1592056369771) 1099511627776 := root129_rup_cert (1592056369771 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P07AtanValue.lo = N3.frac (1592056369769) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G009082P07AtanValue.hi = N3.frac (1592056369771) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1592056369769 : Int) * 1099511627776 = (1592056369769 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P07AtanPositive.lo) = q11EdgeS002G009082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1592056369771 : Int) * 1099511627776 = (1592056369771 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P07AtanPositive.hi) = q11EdgeS002G009082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P07 : EV := ⟨⟨((-401373962545 : Rat) / 549755813888), ((-802747925087 : Rat) / 1099511627776)⟩, ⟨((541145743739 : Rat) / 2199023255552), ((270572871871 : Rat) / 1099511627776)⟩, ⟨((1592056369769 : Rat) / 1099511627776), ((1592056369771 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G009082P07AtU_exact : edge q11EdgeS002G009082P07U q11EdgeS002G009082Y = q11EdgeS002G009082P07 := by
  refine q11Edge082_exact q11EdgeS002G009082P07U q11EdgeS002G009082Y q11EdgeS002G009082P07LogArgument q11EdgeS002G009082P07AtanArgument q11EdgeS002G009082P07LogValue q11EdgeS002G009082P07AtanValue q11EdgeS002G009082P07
    q11EdgeS002G009082P07LogArgument_exact q11EdgeS002G009082P07AtanArgument_exact q11EdgeS002G009082P07LogValue_exact q11EdgeS002G009082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P07U = N3.frac (49819220481864186467) (39247151049353680625) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (39247151049353680625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39247151049353680624 rfl
  have hInt18 : (0 : Int) * 39247151049353680625 ≤ (49819220481864186467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49819220481864186467 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P07LogValue.lo = N3.frac (541145743739) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082P07LogValue.hi = N3.frac (270572871871) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (541145743739 : Int) * (2199023255552 : Int) = (541145743739 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.lo) = N3.frac (541145743739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (270572871871 : Int) * (1099511627776 : Int) = (270572871871 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.hi) = N3.frac (270572871871) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P07AtanValue.lo = N3.frac (1592056369769) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G009082P07AtanValue.hi = N3.frac (1592056369771) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((541145743739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1657877511813 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1657877511813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39247151049353680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49819220481864186467 : Int) * (-1657877511813 : Int) * (86305397871690823793461166080000 : Int) = (-82594165292936244351705427234671 : Int) * 39247151049353680625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.lo) - (1 : Rat))) = N3.frac (-82594165292936244351705427234671) (86305397871690823793461166080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (1592056369769 : Int) * (2157634946792270594836529152 : Int) = (489575678795385182743515625 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P07AtanValue.lo) = N3.frac (489575678795385182743515625) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86305397871690823793461166080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82594165292936244351705427234671 : Int) * 2157634946792270594836529152 + (489575678795385182743515625 : Int) * 86305397871690823793461166080000) * (86305397871690823793461166080000 : Int) = (-63011138141120837041964802234671 : Int) * 86305397871690823793461166080000 * 2157634946792270594836529152 := rfl
  have hBridge57 : ((q11EdgeS002G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P07AtanValue.lo)) = N3.frac (-63011138141120837041964802234671) (86305397871690823793461166080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((270572871871 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828938755905 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.hi) - (1 : Rat)) = N3.frac (-828938755905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39247151049353680625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8630539787169082379346116608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49819220481864186467 : Int) * (-828938755905 : Int) * (8630539787169082379346116608000 : Int) = (-8259416529278678669025983467527 : Int) * 39247151049353680625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.hi) - (1 : Rat))) = N3.frac (-8259416529278678669025983467527) (8630539787169082379346116608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (1592056369771 : Int) * (2157634946792270594836529152 : Int) = (489575678796000205789296875 : Int) * 62795441678965889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P07AtanValue.hi) = N3.frac (489575678796000205789296875) (2157634946792270594836529152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8630539787169082379346116608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2157634946792270594836529152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8630539787169082379346116608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-8259416529278678669025983467527 : Int) * 2157634946792270594836529152 + (489575678796000205789296875 : Int) * 8630539787169082379346116608000) * (8630539787169082379346116608000 : Int) = (-6301113814094677845868795967527 : Int) * 8630539787169082379346116608000 * 2157634946792270594836529152 := rfl
  have hBridge77 : ((q11EdgeS002G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P07AtanValue.hi)) = N3.frac (-6301113814094677845868795967527) (8630539787169082379346116608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86305397871690823793461166080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-802747925090 : Int) * 86305397871690823793461166080000 ≤ (-63011138141120837041964802234671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4540513071397253870855393378304 rfl
  have hInt80 : (-63011138141120837041964802234671 : Int) * 1099511627776 < ((-802747925090 : Int)+1) * 86305397871690823793461166080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81764884800293569922605772701695 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P07AtanValue.lo))) = N3.frac (-802747925090) 1099511627776 := root129_rdn_cert (-802747925090 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8630539787169082379346116608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-802747925087 : Int)-1) * 8630539787169082379346116608000 < (-6301113814094677845868795967527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2330915355512122081660054274047 rfl
  have hInt84 : (-6301113814094677845868795967527 : Int) * 1099511627776 ≤ (-802747925087 : Int) * 8630539787169082379346116608000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6299624431656960297686062333952 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P07AtanValue.hi))) = N3.frac (-802747925087) 1099511627776 := root129_rup_cert (-802747925087 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P07.g.lo = N3.frac (-401373962545) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-802747925090 : Int) * 549755813888 = (-401373962545 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P07AtanValue.lo))) = q11EdgeS002G009082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P07.g.hi = N3.frac (-802747925087) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-802747925087 : Int) * 1099511627776 = (-802747925087 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P07AtanValue.hi))) = q11EdgeS002G009082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P07.l.lo = N3.frac (541145743739) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (541145743739 : Int) * 2199023255552 = (541145743739 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.lo) = q11EdgeS002G009082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P07.l.hi = N3.frac (270572871871) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (270572871871 : Int) * 1099511627776 = (270572871871 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P07LogValue.hi) = q11EdgeS002G009082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P07.a.lo = N3.frac (1592056369769) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1592056369769 : Int) * 1099511627776 = (1592056369769 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G009082P07AtanValue.lo = q11EdgeS002G009082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P07.a.hi = N3.frac (1592056369771) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1592056369771 : Int) * 1099511627776 = (1592056369771 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G009082P07AtanValue.hi = q11EdgeS002G009082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P07_exact : edge (q11EdgeS002G009082X - pinnedEdge 7) q11EdgeS002G009082Y = q11EdgeS002G009082P07 := by
  rw [q11EdgeS002G009082P07U_exact]
  exact q11EdgeS002G009082P07AtU_exact

end Li2Lean.P0.Q11Data
end
