/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G008.Coordinates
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
def q11EdgeS002G008082P06U : Rat := ((7005420597929447921601 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082P06LogArgument : Rat := ((49681834300573813938031346670562418642403201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082P06AtanArgument : Rat := ((2335140199309815973867 : Rat) / 259468804950000000000)
theorem q11EdgeS002G008082P06U_exact : q11EdgeS002G008082X - pinnedEdge 6 = q11EdgeS002G008082P06U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (32 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (7005420597929447921601 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 6) = N3.frac (7005420597929447921601) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P06U = N3.frac (7005420597929447921601) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7005420597929447921601 : Int) * 5023108504669233245000 = (7005420597929447921601 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 6) = q11EdgeS002G008082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P06LogArgument_exact : q11EdgeS002G008082P06U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P06LogArgument := by
  have hBridge1 : q11EdgeS002G008082P06U = N3.frac (7005420597929447921601) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7005420597929447921601 : Int) * (7005420597929447921601 : Int) * (25231619049680380424685904096213230025000000 : Int) = (49075917753894183637508846670562418642403201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082P06U * q11EdgeS002G008082P06U) = N3.frac (49075917753894183637508846670562418642403201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06U ^ 2) = (q11EdgeS002G008082P06U * q11EdgeS002G008082P06U) := pow_two q11EdgeS002G008082P06U
  have hBridge8 : (q11EdgeS002G008082P06U ^ 2) = N3.frac (49075917753894183637508846670562418642403201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49075917753894183637508846670562418642403201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (49681834300573813938031346670562418642403201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P06U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (49681834300573813938031346670562418642403201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P06LogArgument = N3.frac (49681834300573813938031346670562418642403201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49681834300573813938031346670562418642403201 : Int) * 25231619049680380424685904096213230025000000 = (49681834300573813938031346670562418642403201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082P06U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P06AtanArgument_exact : q11EdgeS002G008082P06U / q11EdgeS002G008082Y = q11EdgeS002G008082P06AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P06U = N3.frac (7005420597929447921601) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7005420597929447921601 : Int) * 1004621700933846649 * (259468804950000000000 : Int) = (2335140199309815973867 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P06U / q11EdgeS002G008082Y) = N3.frac (2335140199309815973867) (259468804950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P06AtanArgument = N3.frac (2335140199309815973867) (259468804950000000000) := rfl
  have hInt10 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2335140199309815973867 : Int) * 259468804950000000000 = (2335140199309815973867 : Int) * 259468804950000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P06U / q11EdgeS002G008082Y) = q11EdgeS002G008082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P06LogK : Int := 1
def q11EdgeS002G008082P06LogDown : Rat := ((1082486113855 : Rat) / 1099511627776)
def q11EdgeS002G008082P06LogUp : Rat := ((16913845529 : Rat) / 17179869184)
def q11EdgeS002G008082P06LogY : Rat := ((-17025513921 : Rat) / 2181997741631)
theorem q11EdgeS002G008082P06LogK_exact : logRed q11EdgeS002G008082P06LogArgument = q11EdgeS002G008082P06LogK := by
  have hBridge1 : q11EdgeS002G008082P06LogArgument = N3.frac (49681834300573813938031346670562418642403201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5650495694422861768137836385941647665163199 : Int) * 49681834300573813938031346670562418642403201 + (11125999891393353651750967558529783852909089 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P06LogArgument.num = (49681834300573813938031346670562418642403201 : Int) ∧ q11EdgeS002G008082P06LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (-5650495694422861768137836385941647665163199) (11125999891393353651750967558529783852909089) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49681834300573813938031346670562418642403201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49681834300573813938031346670562418642403201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49681834300573813938031346670562418642403201 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50463238099360760849371808192426460050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49681834300573813938031346670562418642403201 : Int) * 1 * (50463238099360760849371808192426460050000000 : Int) = (49681834300573813938031346670562418642403201 : Int) * 25231619049680380424685904096213230025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P06LogArgument / pow2z (1 : Int)) = N3.frac (49681834300573813938031346670562418642403201) (50463238099360760849371808192426460050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50463238099360760849371808192426460050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50463238099360760849371808192426460049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49681834300573813938031346670562418642403201 : Int) * 3 ≤ (4 : Int) * 50463238099360760849371808192426460050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52807449495721601583393192758018584272790397 rfl
  have hBridge42 : (q11EdgeS002G008082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50463238099360760849371808192426460050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50463238099360760849371808192426460049999999 rfl
  have hInt45 : (2 : Int) * 50463238099360760849371808192426460050000000 ≤ (49681834300573813938031346670562418642403201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48119026702999920115350423626834335827209603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G008082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49681834300573813938031346670562418642403201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G008082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G008082P06LogDown_exact : rdn (q11EdgeS002G008082P06LogArgument / pow2z q11EdgeS002G008082P06LogK) = q11EdgeS002G008082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogArgument = N3.frac (49681834300573813938031346670562418642403201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50463238099360760849371808192426460050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49681834300573813938031346670562418642403201 : Int) * 1 * (50463238099360760849371808192426460050000000 : Int) = (49681834300573813938031346670562418642403201 : Int) * 25231619049680380424685904096213230025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P06LogArgument / pow2z q11EdgeS002G008082P06LogK) = N3.frac (49681834300573813938031346670562418642403201) (50463238099360760849371808192426460050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50463238099360760849371808192426460050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1082486113855 : Int) * 50463238099360760849371808192426460050000000 ≤ (49681834300573813938031346670562418642403201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4818242332885102449272160521402595272910976 rfl
  have hInt18 : (49681834300573813938031346670562418642403201 : Int) * 1099511627776 < ((1082486113855 : Int)+1) * 50463238099360760849371808192426460050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45644995766475658400099647671023864777089023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P06LogArgument / pow2z q11EdgeS002G008082P06LogK)) = N3.frac (1082486113855) 1099511627776 := root129_rdn_cert (1082486113855 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P06LogDown = N3.frac (1082486113855) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082486113855 : Int) * 1099511627776 = (1082486113855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P06LogArgument / pow2z q11EdgeS002G008082P06LogK)) = q11EdgeS002G008082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P06LogUp_exact : rup (q11EdgeS002G008082P06LogArgument / pow2z q11EdgeS002G008082P06LogK) = q11EdgeS002G008082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G008082P06LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogArgument = N3.frac (49681834300573813938031346670562418642403201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50463238099360760849371808192426460050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49681834300573813938031346670562418642403201 : Int) * 1 * (50463238099360760849371808192426460050000000 : Int) = (49681834300573813938031346670562418642403201 : Int) * 25231619049680380424685904096213230025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P06LogArgument / pow2z q11EdgeS002G008082P06LogK) = N3.frac (49681834300573813938031346670562418642403201) (50463238099360760849371808192426460050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50463238099360760849371808192426460050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1082486113856 : Int)-1) * 50463238099360760849371808192426460050000000 < (49681834300573813938031346670562418642403201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4818242332885102449272160521402595272910975 rfl
  have hInt18 : (49681834300573813938031346670562418642403201 : Int) * 1099511627776 ≤ (1082486113856 : Int) * 50463238099360760849371808192426460050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45644995766475658400099647671023864777089024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P06LogArgument / pow2z q11EdgeS002G008082P06LogK)) = N3.frac (1082486113856) 1099511627776 := root129_rup_cert (1082486113856 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P06LogUp = N3.frac (16913845529) (17179869184) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1082486113856 : Int) * 17179869184 = (16913845529 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P06LogArgument / pow2z q11EdgeS002G008082P06LogK)) = q11EdgeS002G008082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P06LogY_exact : logCoordinate q11EdgeS002G008082P06LogDown = q11EdgeS002G008082P06LogY := by
  have hBridge1 : q11EdgeS002G008082P06LogDown = N3.frac (1082486113855) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1082486113855 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-17025513921 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P06LogDown - (1 : Rat)) = N3.frac (-17025513921) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1082486113855 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2181997741631 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P06LogDown + (1 : Rat)) = N3.frac (2181997741631) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-17025513921 : Int) * 1099511627776 * (2181997741631 : Int) = (-17025513921 : Int) * 1099511627776 * (2181997741631 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P06LogDown - (1 : Rat)) / (q11EdgeS002G008082P06LogDown + (1 : Rat))) = N3.frac (-17025513921) (2181997741631) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P06LogDown = ((q11EdgeS002G008082P06LogDown - (1 : Rat)) / (q11EdgeS002G008082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P06LogDown = N3.frac (-17025513921) (2181997741631) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt23 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-17025513921 : Int) * 2181997741631 = (-17025513921 : Int) * 2181997741631 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P06LogDown = q11EdgeS002G008082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P06LogH0 : Rat := ((941916730419817662309907060406238156600265132467326875766889103945661913385039277109910907491624909838803246953197396541694732 : Rat) / 941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385)
def q11EdgeS002G008082P06LogH1 : Rat := ((197838571946363569688334914531874243139031049516523655878843497235155179770412353703914981355664112801 : Rat) / 593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355)
def q11EdgeS002G008082P06LogH2 : Rat := ((8310657654671304930763083668261487359595805446258431994403320086805317866592 : Rat) / 41551481220288432744066044327856950422189058024713067250151924982480184413185)
def q11EdgeS002G008082P06LogH3 : Rat := ((249362094934281502873349887092141285330672529770551 : Rat) / 1745452008053140648282784470980011996041465210755917)
def q11EdgeS002G008082P06LogH4 : Rat := ((52374864402429094019089940 : Rat) / 471350300303795638823475939)
def q11EdgeS002G008082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P06LogP1 : Rat := ((289868124274164794241 : Rat) / 4761114144482784230540161)
def q11EdgeS002G008082P06LogP2 : Rat := ((84023529470222645222135682169209866766081 : Rat) / 22668207896794034393282915207532623325213833905921)
def q11EdgeS002G008082P06LogP3 : Rat := ((24355742882428445701464224727634685682279441969513621442939521 : Rat) / 107925925247502422711859855397031040057633916947306668182212792162286193281)
def q11EdgeS002G008082P06LogP4 : Rat := ((7059953504633373355666993945061257380926549754166630547547053815478883297172098561 : Rat) / 513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241)
def q11EdgeS002G008082P06LogP5 : Rat := ((2046455479850891942347611949772438848353044847015412451503700687716409239552732735069809623142737187201 : Rat) / 2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801)
def q11EdgeS002G008082P06LogP6 : Rat := ((593202211354963892611705142494576940583891123123692148611444575128126880383236772309400973677211732778960973626501263709441 : Rat) / 11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961)
theorem q11EdgeS002G008082P06LogH6_exact : hsum (q11EdgeS002G008082P06LogY ^ 2) 6 0 = q11EdgeS002G008082P06LogH6 := by
  have hBridge1 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt2 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge6 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge8 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P06LogH5_exact : hsum (q11EdgeS002G008082P06LogY ^ 2) 5 1 = q11EdgeS002G008082P06LogH5 := by
  have hBridge1 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt2 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge6 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge8 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289868124274164794241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4761114144482784230540161 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH6)) = q11EdgeS002G008082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 5 0 q11EdgeS002G008082P06LogH6 q11EdgeS002G008082P06LogH5 q11EdgeS002G008082P06LogH6_exact hBridge32
theorem q11EdgeS002G008082P06LogH4_exact : hsum (q11EdgeS002G008082P06LogY ^ 2) 4 2 = q11EdgeS002G008082P06LogH4 := by
  have hBridge1 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt2 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge6 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge8 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogH4 = N3.frac (52374864402429094019089940) (471350300303795638823475939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52372255589310626535941771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289868124274164794241 : Int) * (1 : Int) * (52372255589310626535941771 : Int) = (289868124274164794241 : Int) * 4761114144482784230540161 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH5) = N3.frac (289868124274164794241) (52372255589310626535941771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52372255589310626535941771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (471350300303795638823475939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52372255589310626535941771 + (289868124274164794241 : Int) * 9) * (471350300303795638823475939 : Int) = (52374864402429094019089940 : Int) * 9 * 52372255589310626535941771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH5)) = N3.frac (52374864402429094019089940) (471350300303795638823475939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (471350300303795638823475939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (471350300303795638823475939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52374864402429094019089940 : Int) * 471350300303795638823475939 = (52374864402429094019089940 : Int) * 471350300303795638823475939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH5)) = q11EdgeS002G008082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 4 1 q11EdgeS002G008082P06LogH5 q11EdgeS002G008082P06LogH4 q11EdgeS002G008082P06LogH5_exact hBridge32
theorem q11EdgeS002G008082P06LogH3_exact : hsum (q11EdgeS002G008082P06LogY ^ 2) 3 3 = q11EdgeS002G008082P06LogH3 := by
  have hBridge1 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt2 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge6 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge8 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogH3 = N3.frac (249362094934281502873349887092141285330672529770551) (1745452008053140648282784470980011996041465210755917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P06LogH4 = N3.frac (52374864402429094019089940) (471350300303795638823475939) := rfl
  have hInt19 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (471350300303795638823475939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249350286864734378326112067282858856577352172965131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289868124274164794241 : Int) * (52374864402429094019089940 : Int) * (249350286864734378326112067282858856577352172965131 : Int) = (1686867078160649605402829897489821902908115060 : Int) * 4761114144482784230540161 * 471350300303795638823475939 := rfl
  have hBridge23 : ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH4) = N3.frac (1686867078160649605402829897489821902908115060) (249350286864734378326112067282858856577352172965131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249350286864734378326112067282858856577352172965131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1745452008053140648282784470980011996041465210755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249350286864734378326112067282858856577352172965131 + (1686867078160649605402829897489821902908115060 : Int) * 7) * (1745452008053140648282784470980011996041465210755917 : Int) = (249362094934281502873349887092141285330672529770551 : Int) * 7 * 249350286864734378326112067282858856577352172965131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH4)) = N3.frac (249362094934281502873349887092141285330672529770551) (1745452008053140648282784470980011996041465210755917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1745452008053140648282784470980011996041465210755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1745452008053140648282784470980011996041465210755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249362094934281502873349887092141285330672529770551 : Int) * 1745452008053140648282784470980011996041465210755917 = (249362094934281502873349887092141285330672529770551 : Int) * 1745452008053140648282784470980011996041465210755917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH4)) = q11EdgeS002G008082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 3 2 q11EdgeS002G008082P06LogH4 q11EdgeS002G008082P06LogH3 q11EdgeS002G008082P06LogH4_exact hBridge32
theorem q11EdgeS002G008082P06LogH2_exact : hsum (q11EdgeS002G008082P06LogY ^ 2) 2 4 = q11EdgeS002G008082P06LogH2 := by
  have hBridge1 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt2 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge6 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge8 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogH2 = N3.frac (8310657654671304930763083668261487359595805446258431994403320086805317866592) (41551481220288432744066044327856950422189058024713067250151924982480184413185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P06LogH3 = N3.frac (249362094934281502873349887092141285330672529770551) (1745452008053140648282784470980011996041465210755917) := rfl
  have hInt19 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1745452008053140648282784470980011996041465210755917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8310296244057686548813208865571390084437811604942613450030384996496036882637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289868124274164794241 : Int) * (249362094934281502873349887092141285330672529770551 : Int) * (8310296244057686548813208865571390084437811604942613450030384996496036882637 : Int) = (72282122723676389974960538019455031598768263163708874587018061856196791 : Int) * 4761114144482784230540161 * 1745452008053140648282784470980011996041465210755917 := rfl
  have hBridge23 : ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH3) = N3.frac (72282122723676389974960538019455031598768263163708874587018061856196791) (8310296244057686548813208865571390084437811604942613450030384996496036882637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8310296244057686548813208865571390084437811604942613450030384996496036882637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41551481220288432744066044327856950422189058024713067250151924982480184413185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8310296244057686548813208865571390084437811604942613450030384996496036882637 + (72282122723676389974960538019455031598768263163708874587018061856196791 : Int) * 5) * (41551481220288432744066044327856950422189058024713067250151924982480184413185 : Int) = (8310657654671304930763083668261487359595805446258431994403320086805317866592 : Int) * 5 * 8310296244057686548813208865571390084437811604942613450030384996496036882637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH3)) = N3.frac (8310657654671304930763083668261487359595805446258431994403320086805317866592) (41551481220288432744066044327856950422189058024713067250151924982480184413185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41551481220288432744066044327856950422189058024713067250151924982480184413185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41551481220288432744066044327856950422189058024713067250151924982480184413185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8310657654671304930763083668261487359595805446258431994403320086805317866592 : Int) * 41551481220288432744066044327856950422189058024713067250151924982480184413185 = (8310657654671304930763083668261487359595805446258431994403320086805317866592 : Int) * 41551481220288432744066044327856950422189058024713067250151924982480184413185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH3)) = q11EdgeS002G008082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 2 3 q11EdgeS002G008082P06LogH3 q11EdgeS002G008082P06LogH2 q11EdgeS002G008082P06LogH3_exact hBridge32
theorem q11EdgeS002G008082P06LogH1_exact : hsum (q11EdgeS002G008082P06LogY ^ 2) 1 5 = q11EdgeS002G008082P06LogH1 := by
  have hBridge1 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt2 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge6 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge8 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogH1 = N3.frac (197838571946363569688334914531874243139031049516523655878843497235155179770412353703914981355664112801) (593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P06LogH2 = N3.frac (8310657654671304930763083668261487359595805446258431994403320086805317866592) (41551481220288432744066044327856950422189058024713067250151924982480184413185) := rfl
  have hInt19 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41551481220288432744066044327856950422189058024713067250151924982480184413185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197831344962126036786106476747173632263228839533402343516207999097903207813937216861279000965360422785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289868124274164794241 : Int) * (8310657654671304930763083668261487359595805446258431994403320086805317866592 : Int) * (197831344962126036786106476747173632263228839533402343516207999097903207813937216861279000965360422785 : Int) = (2408994745844300742812594900203625267403327707104120878499379083990652158378947545326796767896672 : Int) * 4761114144482784230540161 * 41551481220288432744066044327856950422189058024713067250151924982480184413185 := rfl
  have hBridge23 : ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH2) = N3.frac (2408994745844300742812594900203625267403327707104120878499379083990652158378947545326796767896672) (197831344962126036786106476747173632263228839533402343516207999097903207813937216861279000965360422785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197831344962126036786106476747173632263228839533402343516207999097903207813937216861279000965360422785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197831344962126036786106476747173632263228839533402343516207999097903207813937216861279000965360422785 + (2408994745844300742812594900203625267403327707104120878499379083990652158378947545326796767896672 : Int) * 3) * (593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355 : Int) = (197838571946363569688334914531874243139031049516523655878843497235155179770412353703914981355664112801 : Int) * 3 * 197831344962126036786106476747173632263228839533402343516207999097903207813937216861279000965360422785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH2)) = N3.frac (197838571946363569688334914531874243139031049516523655878843497235155179770412353703914981355664112801) (593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197838571946363569688334914531874243139031049516523655878843497235155179770412353703914981355664112801 : Int) * 593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355 = (197838571946363569688334914531874243139031049516523655878843497235155179770412353703914981355664112801 : Int) * 593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH2)) = q11EdgeS002G008082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 1 4 q11EdgeS002G008082P06LogH2 q11EdgeS002G008082P06LogH1 q11EdgeS002G008082P06LogH2_exact hBridge32
theorem q11EdgeS002G008082P06LogH0_exact : hsum (q11EdgeS002G008082P06LogY ^ 2) 0 6 = q11EdgeS002G008082P06LogH0 := by
  have hBridge1 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt2 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge6 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge8 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P06LogH0 = N3.frac (941916730419817662309907060406238156600265132467326875766889103945661913385039277109910907491624909838803246953197396541694732) (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P06LogH1 = N3.frac (197838571946363569688334914531874243139031049516523655878843497235155179770412353703914981355664112801) (593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355) := rfl
  have hInt19 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (289868124274164794241 : Int) * (197838571946363569688334914531874243139031049516523655878843497235155179770412353703914981355664112801 : Int) * (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 : Int) = (19115698586390602646036316443611777134386141402468624259343308825595278751149783976012918558006566083761086016664659726347 : Int) * 4761114144482784230540161 * 593494034886378110358319430241520896789686518600207030548623997293709623441811650583837002896081268355 := rfl
  have hBridge23 : ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH1) = N3.frac (19115698586390602646036316443611777134386141402468624259343308825595278751149783976012918558006566083761086016664659726347) (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 + (19115698586390602646036316443611777134386141402468624259343308825595278751149783976012918558006566083761086016664659726347 : Int) * 1) * (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 : Int) = (941916730419817662309907060406238156600265132467326875766889103945661913385039277109910907491624909838803246953197396541694732 : Int) * 1 * 941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH1)) = N3.frac (941916730419817662309907060406238156600265132467326875766889103945661913385039277109910907491624909838803246953197396541694732) (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (941916730419817662309907060406238156600265132467326875766889103945661913385039277109910907491624909838803246953197396541694732 : Int) * 941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 = (941916730419817662309907060406238156600265132467326875766889103945661913385039277109910907491624909838803246953197396541694732 : Int) * 941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P06LogY ^ 2) * q11EdgeS002G008082P06LogH1)) = q11EdgeS002G008082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 0 5 q11EdgeS002G008082P06LogH1 q11EdgeS002G008082P06LogH0 q11EdgeS002G008082P06LogH1_exact hBridge32
theorem q11EdgeS002G008082P06LogP0_exact : (q11EdgeS002G008082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P06LogP0 := by
  have hBridge1 : q11EdgeS002G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P06LogP1_exact : (q11EdgeS002G008082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P06LogP1 := by
  have hBridge1 : q11EdgeS002G008082P06LogP1 = N3.frac (289868124274164794241) (4761114144482784230540161) := rfl
  have hBridge2 : q11EdgeS002G008082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt4 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge8 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge10 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (289868124274164794241 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 1 * 4761114144482784230540161 := rfl
  have hBridge15 : (q11EdgeS002G008082P06LogP0 * (q11EdgeS002G008082P06LogY ^ 2)) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289868124274164794241 : Int) * 4761114144482784230540161 = (289868124274164794241 : Int) * 4761114144482784230540161 := rfl
  have hBridge19 : (q11EdgeS002G008082P06LogP0 * (q11EdgeS002G008082P06LogY ^ 2)) = q11EdgeS002G008082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 0 q11EdgeS002G008082P06LogP0 q11EdgeS002G008082P06LogP1 q11EdgeS002G008082P06LogP0_exact hBridge19
theorem q11EdgeS002G008082P06LogP2_exact : (q11EdgeS002G008082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P06LogP2 := by
  have hBridge1 : q11EdgeS002G008082P06LogP2 = N3.frac (84023529470222645222135682169209866766081) (22668207896794034393282915207532623325213833905921) := rfl
  have hBridge2 : q11EdgeS002G008082P06LogP1 = N3.frac (289868124274164794241) (4761114144482784230540161) := rfl
  have hBridge3 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt4 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge8 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge10 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge9.trans hBridge8
  have hInt11 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22668207896794034393282915207532623325213833905921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289868124274164794241 : Int) * (289868124274164794241 : Int) * (22668207896794034393282915207532623325213833905921 : Int) = (84023529470222645222135682169209866766081 : Int) * 4761114144482784230540161 * 4761114144482784230540161 := rfl
  have hBridge15 : (q11EdgeS002G008082P06LogP1 * (q11EdgeS002G008082P06LogY ^ 2)) = N3.frac (84023529470222645222135682169209866766081) (22668207896794034393282915207532623325213833905921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22668207896794034393282915207532623325213833905921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22668207896794034393282915207532623325213833905921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84023529470222645222135682169209866766081 : Int) * 22668207896794034393282915207532623325213833905921 = (84023529470222645222135682169209866766081 : Int) * 22668207896794034393282915207532623325213833905921 := rfl
  have hBridge19 : (q11EdgeS002G008082P06LogP1 * (q11EdgeS002G008082P06LogY ^ 2)) = q11EdgeS002G008082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 1 q11EdgeS002G008082P06LogP1 q11EdgeS002G008082P06LogP2 q11EdgeS002G008082P06LogP1_exact hBridge19
theorem q11EdgeS002G008082P06LogP3_exact : (q11EdgeS002G008082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P06LogP3 := by
  have hBridge1 : q11EdgeS002G008082P06LogP3 = N3.frac (24355742882428445701464224727634685682279441969513621442939521) (107925925247502422711859855397031040057633916947306668182212792162286193281) := rfl
  have hBridge2 : q11EdgeS002G008082P06LogP2 = N3.frac (84023529470222645222135682169209866766081) (22668207896794034393282915207532623325213833905921) := rfl
  have hBridge3 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt4 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge8 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge10 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge9.trans hBridge8
  have hInt11 : (22668207896794034393282915207532623325213833905921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107925925247502422711859855397031040057633916947306668182212792162286193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84023529470222645222135682169209866766081 : Int) * (289868124274164794241 : Int) * (107925925247502422711859855397031040057633916947306668182212792162286193281 : Int) = (24355742882428445701464224727634685682279441969513621442939521 : Int) * 22668207896794034393282915207532623325213833905921 * 4761114144482784230540161 := rfl
  have hBridge15 : (q11EdgeS002G008082P06LogP2 * (q11EdgeS002G008082P06LogY ^ 2)) = N3.frac (24355742882428445701464224727634685682279441969513621442939521) (107925925247502422711859855397031040057633916947306668182212792162286193281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107925925247502422711859855397031040057633916947306668182212792162286193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107925925247502422711859855397031040057633916947306668182212792162286193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24355742882428445701464224727634685682279441969513621442939521 : Int) * 107925925247502422711859855397031040057633916947306668182212792162286193281 = (24355742882428445701464224727634685682279441969513621442939521 : Int) * 107925925247502422711859855397031040057633916947306668182212792162286193281 := rfl
  have hBridge19 : (q11EdgeS002G008082P06LogP2 * (q11EdgeS002G008082P06LogY ^ 2)) = q11EdgeS002G008082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 2 q11EdgeS002G008082P06LogP2 q11EdgeS002G008082P06LogP3 q11EdgeS002G008082P06LogP2_exact hBridge19
theorem q11EdgeS002G008082P06LogP4_exact : (q11EdgeS002G008082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P06LogP4 := by
  have hBridge1 : q11EdgeS002G008082P06LogP4 = N3.frac (7059953504633373355666993945061257380926549754166630547547053815478883297172098561) (513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241) := rfl
  have hBridge2 : q11EdgeS002G008082P06LogP3 = N3.frac (24355742882428445701464224727634685682279441969513621442939521) (107925925247502422711859855397031040057633916947306668182212792162286193281) := rfl
  have hBridge3 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt4 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge8 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge10 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge9.trans hBridge8
  have hInt11 : (107925925247502422711859855397031040057633916947306668182212792162286193281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24355742882428445701464224727634685682279441969513621442939521 : Int) * (289868124274164794241 : Int) * (513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241 : Int) = (7059953504633373355666993945061257380926549754166630547547053815478883297172098561 : Int) * 107925925247502422711859855397031040057633916947306668182212792162286193281 * 4761114144482784230540161 := rfl
  have hBridge15 : (q11EdgeS002G008082P06LogP3 * (q11EdgeS002G008082P06LogY ^ 2)) = N3.frac (7059953504633373355666993945061257380926549754166630547547053815478883297172098561) (513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7059953504633373355666993945061257380926549754166630547547053815478883297172098561 : Int) * 513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241 = (7059953504633373355666993945061257380926549754166630547547053815478883297172098561 : Int) * 513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241 := rfl
  have hBridge19 : (q11EdgeS002G008082P06LogP3 * (q11EdgeS002G008082P06LogY ^ 2)) = q11EdgeS002G008082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 3 q11EdgeS002G008082P06LogP3 q11EdgeS002G008082P06LogP4 q11EdgeS002G008082P06LogP3_exact hBridge19
theorem q11EdgeS002G008082P06LogP5_exact : (q11EdgeS002G008082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P06LogP5 := by
  have hBridge1 : q11EdgeS002G008082P06LogP5 = N3.frac (2046455479850891942347611949772438848353044847015412451503700687716409239552732735069809623142737187201) (2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801) := rfl
  have hBridge2 : q11EdgeS002G008082P06LogP4 = N3.frac (7059953504633373355666993945061257380926549754166630547547053815478883297172098561) (513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241) := rfl
  have hBridge3 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt4 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge8 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge10 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge9.trans hBridge8
  have hInt11 : (513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7059953504633373355666993945061257380926549754166630547547053815478883297172098561 : Int) * (289868124274164794241 : Int) * (2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801 : Int) = (2046455479850891942347611949772438848353044847015412451503700687716409239552732735069809623142737187201 : Int) * 513847649252275420223653186356295148735659323463382710431709088565982357958278485353971431078858241 * 4761114144482784230540161 := rfl
  have hBridge15 : (q11EdgeS002G008082P06LogP4 * (q11EdgeS002G008082P06LogY ^ 2)) = N3.frac (2046455479850891942347611949772438848353044847015412451503700687716409239552732735069809623142737187201) (2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2046455479850891942347611949772438848353044847015412451503700687716409239552732735069809623142737187201 : Int) * 2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801 = (2046455479850891942347611949772438848353044847015412451503700687716409239552732735069809623142737187201 : Int) * 2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801 := rfl
  have hBridge19 : (q11EdgeS002G008082P06LogP4 * (q11EdgeS002G008082P06LogY ^ 2)) = q11EdgeS002G008082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 4 q11EdgeS002G008082P06LogP4 q11EdgeS002G008082P06LogP5 q11EdgeS002G008082P06LogP4_exact hBridge19
theorem q11EdgeS002G008082P06LogP6_exact : (q11EdgeS002G008082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P06LogP6 := by
  have hBridge1 : q11EdgeS002G008082P06LogP6 = N3.frac (593202211354963892611705142494576940583891123123692148611444575128126880383236772309400973677211732778960973626501263709441) (11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961) := rfl
  have hBridge2 : q11EdgeS002G008082P06LogP5 = N3.frac (2046455479850891942347611949772438848353044847015412451503700687716409239552732735069809623142737187201) (2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801) := rfl
  have hBridge3 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hInt4 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge8 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge10 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge9.trans hBridge8
  have hInt11 : (2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2046455479850891942347611949772438848353044847015412451503700687716409239552732735069809623142737187201 : Int) * (289868124274164794241 : Int) * (11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961 : Int) = (593202211354963892611705142494576940583891123123692148611444575128126880383236772309400973677211732778960973626501263709441 : Int) * 2446487310964237069369509153479985830709430509937465992578259118537237189886462668379051674215758190318751911343326576316801 * 4761114144482784230540161 := rfl
  have hBridge15 : (q11EdgeS002G008082P06LogP5 * (q11EdgeS002G008082P06LogY ^ 2)) = N3.frac (593202211354963892611705142494576940583891123123692148611444575128126880383236772309400973677211732778960973626501263709441) (11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (593202211354963892611705142494576940583891123123692148611444575128126880383236772309400973677211732778960973626501263709441 : Int) * 11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961 = (593202211354963892611705142494576940583891123123692148611444575128126880383236772309400973677211732778960973626501263709441 : Int) * 11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961 := rfl
  have hBridge19 : (q11EdgeS002G008082P06LogP5 * (q11EdgeS002G008082P06LogY ^ 2)) = q11EdgeS002G008082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06LogY ^ 2) 5 q11EdgeS002G008082P06LogP5 q11EdgeS002G008082P06LogP6 q11EdgeS002G008082P06LogP5_exact hBridge19
def q11EdgeS002G008082P06LogPositive : QI := ⟨((744964677347 : Rat) / 1099511627776), ((744964677349 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082P06LogPositive_exact : logPos q11EdgeS002G008082P06LogArgument q11EdgeS002G008082P06LogK = q11EdgeS002G008082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P06LogArgument q11EdgeS002G008082P06LogK q11EdgeS002G008082P06LogDown q11EdgeS002G008082P06LogUp q11EdgeS002G008082P06LogY q11EdgeS002G008082P06LogH0 q11EdgeS002G008082P06LogP6 q11EdgeS002G008082P06LogPositive
    q11EdgeS002G008082P06LogDown_exact q11EdgeS002G008082P06LogUp_exact q11EdgeS002G008082P06LogY_exact q11EdgeS002G008082P06LogH0_exact q11EdgeS002G008082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P06LogDown = N3.frac (1082486113855) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P06LogUp = N3.frac (16913845529) (17179869184) := rfl
  have hBridge6 : q11EdgeS002G008082P06LogY = N3.frac (-17025513921) (2181997741631) := rfl
  have hBridge7 : q11EdgeS002G008082P06LogH0 = N3.frac (941916730419817662309907060406238156600265132467326875766889103945661913385039277109910907491624909838803246953197396541694732) (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385) := rfl
  have hBridge8 : q11EdgeS002G008082P06LogP6 = N3.frac (593202211354963892611705142494576940583891123123692148611444575128126880383236772309400973677211732778960973626501263709441) (11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1082486113855 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1082486113854 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2181997741631 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2181997741630 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-17025513921 : Int) * 1 < (0 : Int) * 2181997741631 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17025513920 rfl
  have hBridge16 : q11EdgeS002G008082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082P06LogY) = N3.frac (17025513921) (2181997741631) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-17025513921) (2181997741631))
  have hInt18 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-17025513921 : Int) * (941916730419817662309907060406238156600265132467326875766889103945661913385039277109910907491624909838803246953197396541694732 : Int) * (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 : Int) = (-16036616406185409783938999673162595650439192045113382801026607990090082933896482445566564802568403093370914546981663110281580916598364172 : Int) * 2181997741631 * 941897614721231271707261024089794544823130746325924407142629760636836318106288127325934894573066903272719485867180731881968385 := rfl
  have hBridge22 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0) = N3.frac (-16036616406185409783938999673162595650439192045113382801026607990090082933896482445566564802568403093370914546981663110281580916598364172) (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-16036616406185409783938999673162595650439192045113382801026607990090082933896482445566564802568403093370914546981663110281580916598364172 : Int) * (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 : Int) = (-32073232812370819567877999346325191300878384090226765602053215980180165867792964891133129605136806186741829093963326220563161833196728344 : Int) * 1 * 2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) = N3.frac (-32073232812370819567877999346325191300878384090226765602053215980180165867792964891133129605136806186741829093963326220563161833196728344) (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25415921347541154400688803187499243920835940188458212412280625834421224084924115832460968421246470290892794846345066629293884250715676434394880177486254435971391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17025513921 : Int) * (593202211354963892611705142494576940583891123123692148611444575128126880383236772309400973677211732778960973626501263709441 : Int) * (25415921347541154400688803187499243920835940188458212412280625834421224084924115832460968421246470290892794846345066629293884250715676434394880177486254435971391 : Int) = (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161 : Int) * 2181997741631 * 11648005340529480883094415976421795681278749368591267281563852077221024686751794971322376723918913799691216196699036458432700203902109633638089544961 := rfl
  have hBridge32 : ((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) = N3.frac (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161) (25415921347541154400688803187499243920835940188458212412280625834421224084924115832460968421246470290892794846345066629293884250715676434394880177486254435971391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2181997741631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-17025513921 : Int) * (-17025513921 : Int) * (4761114144482784230540161 : Int) = (289868124274164794241 : Int) * 2181997741631 * 2181997741631 := rfl
  have hBridge37 : (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) = N3.frac (289868124274164794241) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082P06LogY ^ 2) = (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogY) := pow_two q11EdgeS002G008082P06LogY
  have hBridge39 : (q11EdgeS002G008082P06LogY ^ 2) = N3.frac (289868124274164794241) (4761114144482784230540161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4761114144482784230540161 - (289868124274164794241 : Int) * 1) * (4761114144482784230540161 : Int) = (4760824276358510065745920 : Int) * 1 * 4761114144482784230540161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2)) = N3.frac (4760824276358510065745920) (4761114144482784230540161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25415921347541154400688803187499243920835940188458212412280625834421224084924115832460968421246470290892794846345066629293884250715676434394880177486254435971391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4761114144482784230540161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25414373964885720965791309277344938916736016667898585249755084802022648123688388933695792905252978751897872779568517982842872946578950223325159541254229873131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4760824276358510065745920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161 : Int) * 4761114144482784230540161 * (25414373964885720965791309277344938916736016667898585249755084802022648123688388933695792905252978751897872779568517982842872946578950223325159541254229873131520 : Int) = (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161 : Int) * 25415921347541154400688803187499243920835940188458212412280625834421224084924115832460968421246470290892794846345066629293884250715676434394880177486254435971391 * (4760824276358510065745920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))) = N3.frac (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161) (25414373964885720965791309277344938916736016667898585249755084802022648123688388933695792905252978751897872779568517982842872946578950223325159541254229873131520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25414373964885720965791309277344938916736016667898585249755084802022648123688388933695792905252978751897872779568517982842872946578950223325159541254229873131520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161 : Int) * (12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760 : Int) = (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161 : Int) * 1 * 25414373964885720965791309277344938916736016667898585249755084802022648123688388933695792905252978751897872779568517982842872946578950223325159541254229873131520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2)))) = N3.frac (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161) (12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G008082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G008082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G008082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((16913845529 : Int) * 1099511627776 - (1082486113855 : Int) * 17179869184) * (1099511627776 : Int) = (1 : Int) * 17179869184 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G008082P06LogUp - q11EdgeS002G008082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1082486113855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1082486113855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1082486113855 : Int) = (1 : Int) * 1099511627776 * (1082486113855 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082P06LogUp - q11EdgeS002G008082P06LogDown) / q11EdgeS002G008082P06LogDown) = N3.frac (1) (1082486113855) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (195690679529620051436593081435556029658867328342819106423114152975574390552400594789457605370447936389613620402677588467890121688657916719603728467657570023112704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-32073232812370819567877999346325191300878384090226765602053215980180165867792964891133129605136806186741829093963326220563161833196728344 : Int) * 12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760 - (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161 : Int) * 2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935) * (195690679529620051436593081435556029658867328342819106423114152975574390552400594789457605370447936389613620402677588467890121688657916719603728467657570023112704 : Int) = (-3053900507888666554340333560355095760342767006483798061879110360188607652587329861711907222878491949232782703692300391931264512058455410138347862161627326600809 : Int) * 2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 * 12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) = N3.frac (-3053900507888666554340333560355095760342767006483798061879110360188607652587329861711907222878491949232782703692300391931264512058455410138347862161627326600809) (195690679529620051436593081435556029658867328342819106423114152975574390552400594789457605370447936389613620402677588467890121688657916719603728467657570023112704) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (195690679529620051436593081435556029658867328342819106423114152975574390552400594789457605370447936389613620402677588467890121688657916719603728467657570023112704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3053900507888666554340333560355095760342767006483798061879110360188607652587329861711907222878491949232782703692300391931264512058455410138347862161627326600809 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 195690679529620051436593081435556029658867328342819106423114152975574390552400594789457605370447936389613620402677588467890121688657916719603728467657570023112704) * (93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 : Int) = (63223143706287039122402762108956092009759608841538350072905697817358730577300862316173781524046910908129992588799222490902986667745467523023208122113259271155198060783818665859 : Int) * 195690679529620051436593081435556029658867328342819106423114152975574390552400594789457605370447936389613620402677588467890121688657916719603728467657570023112704 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) + ((q11EdgeS002G008082P06LogK : Rat) * L2.lo)) = N3.frac (63223143706287039122402762108956092009759608841538350072905697817358730577300862316173781524046910908129992588799222490902986667745467523023208122113259271155198060783818665859) (93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-32073232812370819567877999346325191300878384090226765602053215980180165867792964891133129605136806186741829093963326220563161833196728344 : Int) * 12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760 + (10099572507391922026112934951088708368916628185090745681102550433763854560619099481992813596512322916892732072393711119809179844628161 : Int) * 2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935) * (978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520 : Int) = (-15269502539443332771701666246441312663357843011027007841734462987782297758961814418766769314758857410822593291568208096758593358811537902060226860194440560267251 : Int) * 2055218468169352374492897700308559984158854890814206607053640703415946946456521808445378119014170060858544641053955778587372736520940335935 * 12707186982442860482895654638672469458368008333949292624877542401011324061844194466847896452626489375948936389784258991421436473289475111662579770627114936565760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) = N3.frac (-15269502539443332771701666246441312663357843011027007841734462987782297758961814418766769314758857410822593291568208096758593358811537902060226860194440560267251) (978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1082486113855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15269502539443332771701666246441312663357843011027007841734462987782297758961814418766769314758857410822593291568208096758593358811537902060226860194440560267251 : Int) * 1082486113855 + (1 : Int) * 978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520) * (978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520 : Int) = (-15269502538539438130352793497595545986150918288767392115669140165179288761697847430488822511232849026974160019558502735813154737068128444711673791444813313495027 : Int) * 978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520 * 1082486113855 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) + ((q11EdgeS002G008082P06LogUp - q11EdgeS002G008082P06LogDown) / q11EdgeS002G008082P06LogDown)) = N3.frac (-15269502538539438130352793497595545986150918288767392115669140165179288761697847430488822511232849026974160019558502735813154737068128444711673791444813313495027) (978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15269502538539438130352793497595545986150918288767392115669140165179288761697847430488822511232849026974160019558502735813154737068128444711673791444813313495027 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520) * (93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 : Int) = (63223143706373241232915240718215509836674003425319533157586326429636509682807222622241113367987799665181178342216737187576497784272789963010344593652433627912079454439432360061 : Int) * 978453397648100257182965407177780148294336641714095532115570764877871952762002973947288026852239681948068102013387942339450608443289583598018642338287850115563520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) + ((q11EdgeS002G008082P06LogUp - q11EdgeS002G008082P06LogDown) / q11EdgeS002G008082P06LogDown)) + ((q11EdgeS002G008082P06LogK : Rat) * L2.hi)) = N3.frac (63223143706373241232915240718215509836674003425319533157586326429636509682807222622241113367987799665181178342216737187576497784272789963010344593652433627912079454439432360061) (93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (744964677347 : Int) * 93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 ≤ (63223143706287039122402762108956092009759608841538350072905697817358730577300862316173781524046910908129992588799222490902986667745467523023208122113259271155198060783818665859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26770876025772183942730813543879498237992707941353407222708991445357611927199428432933071548967978562097560627757129673873725202876391698187423124463510392095051739841727299584 rfl
  have hInt115 : (63223143706287039122402762108956092009759608841538350072905697817358730577300862316173781524046910908129992588799222490902986667745467523023208122113259271155198060783818665859 : Int) * 1099511627776 < ((744964677347 : Int)+1) * 93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66541711487970287483562121558371568760902616929146731261823437761287586204552869344937872173970528703762815922286733845742459836957591112597740977927527559904948260158272700415 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) + ((q11EdgeS002G008082P06LogK : Rat) * L2.lo))) = N3.frac (744964677347) 1099511627776 := root129_rdn_cert (744964677347 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((744964677349 : Int)-1) * 93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 < (63223143706373241232915240718215509836674003425319533157586326429636509682807222622241113367987799665181178342216737187576497784272789963010344593652433627912079454439432360061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28238511359331709743641039170387043457904005507128083318637445608171878640692735443668327815516116787269723165608366308445052532110903210496952170908877867746303812119440654335 rfl
  have hInt119 : (63223143706373241232915240718215509836674003425319533157586326429636509682807222622241113367987799665181178342216737187576497784272789963010344593652433627912079454439432360061 : Int) * 1099511627776 ≤ (744964677349 : Int) * 93312587513742471426292935102251066998895324870500138484532429206645198131752297777870943722938507265860376550043863519616185039833982810785164102391037952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65074076154410761682651895931864023540991319363372055165894983598473319491059562334202615907422390478590653384435497211171132507723079600288211931482160084253696187880559345664 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) + ((q11EdgeS002G008082P06LogUp - q11EdgeS002G008082P06LogDown) / q11EdgeS002G008082P06LogDown)) + ((q11EdgeS002G008082P06LogK : Rat) * L2.hi))) = N3.frac (744964677349) 1099511627776 := root129_rup_cert (744964677349 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082P06LogPositive.lo = N3.frac (744964677347) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G008082P06LogPositive.hi = N3.frac (744964677349) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (744964677347 : Int) * 1099511627776 = (744964677347 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) + ((q11EdgeS002G008082P06LogK : Rat) * L2.lo))) = q11EdgeS002G008082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (744964677349 : Int) * 1099511627776 = (744964677349 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082P06LogY * q11EdgeS002G008082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P06LogY) * q11EdgeS002G008082P06LogP6) / ((1 : Rat) - (q11EdgeS002G008082P06LogY ^ 2))))) + ((q11EdgeS002G008082P06LogUp - q11EdgeS002G008082P06LogDown) / q11EdgeS002G008082P06LogDown)) + ((q11EdgeS002G008082P06LogK : Rat) * L2.hi))) = q11EdgeS002G008082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082P06LogValue : QI := ⟨((744964677347 : Rat) / 1099511627776), ((744964677349 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082P06LogValue_exact : logI q11EdgeS002G008082P06LogArgument = q11EdgeS002G008082P06LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P06LogArgument q11EdgeS002G008082P06LogK q11EdgeS002G008082P06LogPositive q11EdgeS002G008082P06LogValue q11EdgeS002G008082P06LogK_exact q11EdgeS002G008082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P06LogArgument = N3.frac (49681834300573813938031346670562418642403201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (49681834300573813938031346670562418642403201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49681834300573813938031346670562418642403200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P06LogPositive.lo = N3.frac (744964677347) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G008082P06LogPositive.hi = N3.frac (744964677349) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G008082P06LogValue.lo = N3.frac (744964677347) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G008082P06LogValue.hi = N3.frac (744964677349) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (744964677347 : Int) * 1099511627776 = (744964677347 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G008082P06LogPositive.lo = q11EdgeS002G008082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (744964677349 : Int) * 1099511627776 = (744964677349 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G008082P06LogPositive.hi = q11EdgeS002G008082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P06AtanMagnitude : Rat := ((2335140199309815973867 : Rat) / 259468804950000000000)
def q11EdgeS002G008082P06AtanReduced : Rat := ((259468804950000000000 : Rat) / 2335140199309815973867)
def q11EdgeS002G008082P06AtanRatio : Rat := ((259468804950000000000 : Rat) / 2335140199309815973867)
def q11EdgeS002G008082P06AtanDown : Rat := ((61086047033 : Rat) / 549755813888)
def q11EdgeS002G008082P06AtanUp : Rat := ((122172094067 : Rat) / 1099511627776)
def q11EdgeS002G008082P06AtanIndex : Nat := 0
theorem q11EdgeS002G008082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P06AtanArgument = q11EdgeS002G008082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P06AtanArgument = N3.frac (2335140199309815973867) (259468804950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt5 : (0 : Int) * 259468804950000000000 ≤ (2335140199309815973867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2335140199309815973867 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P06AtanMagnitude = N3.frac (2335140199309815973867) (259468804950000000000) := rfl
  have hInt8 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2335140199309815973867 : Int) * 259468804950000000000 = (2335140199309815973867 : Int) * 259468804950000000000 := rfl
  have hBridge11 : q11EdgeS002G008082P06AtanArgument = q11EdgeS002G008082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P06AtanMagnitude = q11EdgeS002G008082P06AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P06AtanMagnitude = N3.frac (2335140199309815973867) (259468804950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt5 : (1 : Int) * 259468804950000000000 < (2335140199309815973867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2075671394359815973866 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259468804950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259468804950000000000 * (2335140199309815973867 : Int) = (259468804950000000000 : Int) * 1 * (2335140199309815973867 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P06AtanMagnitude) = N3.frac (259468804950000000000) (2335140199309815973867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P06AtanReduced = N3.frac (259468804950000000000) (2335140199309815973867) := rfl
  have hInt14 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259468804950000000000 : Int) * 2335140199309815973867 = (259468804950000000000 : Int) * 2335140199309815973867 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P06AtanMagnitude) = q11EdgeS002G008082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P06AtanIndex_exact : atIdx q11EdgeS002G008082P06AtanReduced = q11EdgeS002G008082P06AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P06AtanReduced = N3.frac (259468804950000000000) (2335140199309815973867) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2335140199309815973867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2335140199309815973866 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259468804950000000000 : Int) * 8 < (1 : Int) * 2335140199309815973867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259389759709815973866 rfl
  have hBridge13 : q11EdgeS002G008082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082P06AtanIndex]
theorem q11EdgeS002G008082P06AtanRatio_exact : (q11EdgeS002G008082P06AtanReduced - (q11EdgeS002G008082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P06AtanReduced * ((q11EdgeS002G008082P06AtanIndex : Rat) / 4)) = q11EdgeS002G008082P06AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P06AtanReduced = N3.frac (259468804950000000000) (2335140199309815973867) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259468804950000000000 : Int) * 1 - (0 : Int) * 2335140199309815973867) * (2335140199309815973867 : Int) = (259468804950000000000 : Int) * 2335140199309815973867 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082P06AtanReduced - ((q11EdgeS002G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (259468804950000000000) (2335140199309815973867) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259468804950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2335140199309815973867 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082P06AtanReduced * ((q11EdgeS002G008082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P06AtanReduced * ((q11EdgeS002G008082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259468804950000000000 : Int) * 1 * (2335140199309815973867 : Int) = (259468804950000000000 : Int) * 2335140199309815973867 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P06AtanReduced - ((q11EdgeS002G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P06AtanReduced * ((q11EdgeS002G008082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259468804950000000000) (2335140199309815973867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P06AtanRatio = N3.frac (259468804950000000000) (2335140199309815973867) := rfl
  have hInt35 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2335140199309815973867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259468804950000000000 : Int) * 2335140199309815973867 = (259468804950000000000 : Int) * 2335140199309815973867 := rfl
  have hBridge38 : ((q11EdgeS002G008082P06AtanReduced - ((q11EdgeS002G008082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P06AtanReduced * ((q11EdgeS002G008082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P06AtanDown_exact : rdn q11EdgeS002G008082P06AtanRatio = q11EdgeS002G008082P06AtanDown := by
  have hBridge1 : q11EdgeS002G008082P06AtanRatio = N3.frac (259468804950000000000) (2335140199309815973867) := rfl
  have hInt2 : 0 < (2335140199309815973867 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (122172094066 : Int) * 2335140199309815973867 ≤ (259468804950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 291120854771478226778 rfl
  have hInt4 : (259468804950000000000 : Int) * 1099511627776 < ((122172094066 : Int)+1) * 2335140199309815973867 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2044019344538337747088 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P06AtanRatio) = N3.frac (122172094066) 1099511627776 := root129_rdn_cert (122172094066 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122172094066 : Int) * 549755813888 = (61086047033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P06AtanRatio) = q11EdgeS002G008082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P06AtanUp_exact : rup q11EdgeS002G008082P06AtanRatio = q11EdgeS002G008082P06AtanUp := by
  have hBridge1 : q11EdgeS002G008082P06AtanRatio = N3.frac (259468804950000000000) (2335140199309815973867) := rfl
  have hInt2 : 0 < (2335140199309815973867 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((122172094067 : Int)-1) * 2335140199309815973867 < (259468804950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 291120854771478226777 rfl
  have hInt4 : (259468804950000000000 : Int) * 1099511627776 ≤ (122172094067 : Int) * 2335140199309815973867 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2044019344538337747089 rfl
  have hBridge5 : (rup q11EdgeS002G008082P06AtanRatio) = N3.frac (122172094067) 1099511627776 := root129_rup_cert (122172094067 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P06AtanUp = N3.frac (122172094067) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (122172094067 : Int) * 1099511627776 = (122172094067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P06AtanRatio) = q11EdgeS002G008082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P06AtanH0 : Rat := ((791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447 : Rat) / (315 * 2 ^ 390))
def q11EdgeS002G008082P06AtanH1 : Rat := ((869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417 : Rat) / (315 * 2 ^ 312))
def q11EdgeS002G008082P06AtanH2 : Rat := ((1724047629902350214686086541513042649885633154825420144157416036670198367 : Rat) / (315 * 2 ^ 234))
def q11EdgeS002G008082P06AtanH3 : Rat := ((814279970695636797910035420843333440854532484605 : Rat) / (63 * 2 ^ 156))
def q11EdgeS002G008082P06AtanH4 : Rat := ((299178405241924476137653 : Rat) / (9 * 2 ^ 78))
def q11EdgeS002G008082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P06AtanP1 : Rat := ((3731505142117888103089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G008082P06AtanP2 : Rat := ((13924130625652240289728356772125922691341921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G008082P06AtanP3 : Rat := ((51957965029142501091562526449537698545195809147583942710595293969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G008082P06AtanP4 : Rat := ((193881413680226648611556388318914343790416470593547967975700902379872816705975731970241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G008082P06AtanP5 : Rat := ((723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G008082P06AtanP6 : Rat := ((2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G008082P06AtanH6_exact : hsum (-q11EdgeS002G008082P06AtanDown ^ 2) 6 0 = q11EdgeS002G008082P06AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge8 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (-3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P06AtanH5_exact : hsum (-q11EdgeS002G008082P06AtanDown ^ 2) 5 1 = q11EdgeS002G008082P06AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge8 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (-3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3731505142117888103089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH6)) = q11EdgeS002G008082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P06AtanDown ^ 2) 5 0 q11EdgeS002G008082P06AtanH6 q11EdgeS002G008082P06AtanH5 q11EdgeS002G008082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fb869676c90588c1 : q11EdgeS002G008082P06AtanH4 = N3.frac (299178405241924476137653) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanH4_exact : hsum (-q11EdgeS002G008082P06AtanDown ^ 2) 4 2 = q11EdgeS002G008082P06AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge8 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (-3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P06AtanH4 = N3.frac (299178405241924476137653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fb869676c90588c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-3731505142117888103089 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-339227740192535282099 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH5) = N3.frac (-339227740192535282099) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-339227740192535282099 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (299178405241924476137653 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH5)) = N3.frac (299178405241924476137653) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (299178405241924476137653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (299178405241924476137653 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH5)) = q11EdgeS002G008082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P06AtanDown ^ 2) 4 1 q11EdgeS002G008082P06AtanH5 q11EdgeS002G008082P06AtanH4 q11EdgeS002G008082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_122444cb8d4ab2a9 : q11EdgeS002G008082P06AtanH3 = N3.frac (814279970695636797910035420843333440854532484605) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanH3_exact : hsum (-q11EdgeS002G008082P06AtanDown ^ 2) 3 3 = q11EdgeS002G008082P06AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge8 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (-3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P06AtanH3 = N3.frac (814279970695636797910035420843333440854532484605) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_122444cb8d4ab2a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P06AtanH4 = N3.frac (299178405241924476137653) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fb869676c90588c1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-3731505142117888103089 : Int) * (299178405241924476137653 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-1116385757570870511362471079939393957418510117 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH4) = N3.frac (-1116385757570870511362471079939393957418510117) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-1116385757570870511362471079939393957418510117 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (814279970695636797910035420843333440854532484605 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH4)) = N3.frac (814279970695636797910035420843333440854532484605) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (814279970695636797910035420843333440854532484605 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (814279970695636797910035420843333440854532484605 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH4)) = q11EdgeS002G008082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P06AtanDown ^ 2) 3 2 q11EdgeS002G008082P06AtanH4 q11EdgeS002G008082P06AtanH3 q11EdgeS002G008082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_236dceb28f36b93d : q11EdgeS002G008082P06AtanH2 = N3.frac (1724047629902350214686086541513042649885633154825420144157416036670198367) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanH2_exact : hsum (-q11EdgeS002G008082P06AtanDown ^ 2) 2 4 = q11EdgeS002G008082P06AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge8 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (-3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P06AtanH2 = N3.frac (1724047629902350214686086541513042649885633154825420144157416036670198367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_236dceb28f36b93d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P06AtanH3 = N3.frac (814279970695636797910035420843333440854532484605) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_122444cb8d4ab2a9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-3731505142117888103089 : Int) * (814279970695636797910035420843333440854532484605 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-3038489897774371949494387156153552826409261232303453548708013545444845 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH3) = N3.frac (-3038489897774371949494387156153552826409261232303453548708013545444845) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-3038489897774371949494387156153552826409261232303453548708013545444845 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1724047629902350214686086541513042649885633154825420144157416036670198367 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH3)) = N3.frac (1724047629902350214686086541513042649885633154825420144157416036670198367) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1724047629902350214686086541513042649885633154825420144157416036670198367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1724047629902350214686086541513042649885633154825420144157416036670198367 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH3)) = q11EdgeS002G008082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P06AtanDown ^ 2) 2 3 q11EdgeS002G008082P06AtanH3 q11EdgeS002G008082P06AtanH2 q11EdgeS002G008082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_869033d9005d5f79 : q11EdgeS002G008082P06AtanH1 = N3.frac (869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanH1_exact : hsum (-q11EdgeS002G008082P06AtanDown ^ 2) 1 5 = q11EdgeS002G008082P06AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge8 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (-3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P06AtanH1 = N3.frac (869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_869033d9005d5f79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P06AtanH2 = N3.frac (1724047629902350214686086541513042649885633154825420144157416036670198367) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_236dceb28f36b93d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3731505142117888103089 : Int) * (1724047629902350214686086541513042649885633154825420144157416036670198367 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-6433292596236777488710210226625209760093410879104508635649874626020272467395341263382975455663 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH2) = N3.frac (-6433292596236777488710210226625209760093410879104508635649874626020272467395341263382975455663) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-6433292596236777488710210226625209760093410879104508635649874626020272467395341263382975455663 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH2)) = N3.frac (869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH2)) = q11EdgeS002G008082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P06AtanDown ^ 2) 1 4 q11EdgeS002G008082P06AtanH2 q11EdgeS002G008082P06AtanH1 q11EdgeS002G008082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54dfb8a75adf1d71 : q11EdgeS002G008082P06AtanH0 = N3.frac (791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanH0_exact : hsum (-q11EdgeS002G008082P06AtanDown ^ 2) 0 6 = q11EdgeS002G008082P06AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge8 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (-3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P06AtanH0 = N3.frac (791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54dfb8a75adf1d71
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P06AtanH1 = N3.frac (869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_869033d9005d5f79
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-3731505142117888103089 : Int) * (869655140105698998493622911444480149744922115868741354037941409832312036934820509331972568014417 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-3245122627173668231191863530154908599783566057546871695110431017421504006910430249032702318326580834254017655334234113 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH1) = N3.frac (-3245122627173668231191863530154908599783566057546871695110431017421504006910430249032702318326580834254017655334234113) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-3245122627173668231191863530154908599783566057546871695110431017421504006910430249032702318326580834254017655334234113 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH1)) = N3.frac (791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P06AtanDown ^ 2)) * q11EdgeS002G008082P06AtanH1)) = q11EdgeS002G008082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P06AtanDown ^ 2) 0 5 q11EdgeS002G008082P06AtanH1 q11EdgeS002G008082P06AtanH0 q11EdgeS002G008082P06AtanH1_exact hBridge33
theorem q11EdgeS002G008082P06AtanP0_exact : (q11EdgeS002G008082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P06AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ac16fae4b278a96f : q11EdgeS002G008082P06AtanP1 = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanP1_exact : (q11EdgeS002G008082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P06AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P06AtanP1 = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac16fae4b278a96f
  have hBridge2 : q11EdgeS002G008082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge10 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3731505142117888103089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P06AtanP0 * (q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3731505142117888103089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3731505142117888103089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P06AtanP0 * (q11EdgeS002G008082P06AtanDown ^ 2)) = q11EdgeS002G008082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06AtanDown ^ 2) 0 q11EdgeS002G008082P06AtanP0 q11EdgeS002G008082P06AtanP1 q11EdgeS002G008082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7d432dac64f3c797 : q11EdgeS002G008082P06AtanP2 = N3.frac (13924130625652240289728356772125922691341921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanP2_exact : (q11EdgeS002G008082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P06AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P06AtanP2 = N3.frac (13924130625652240289728356772125922691341921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7d432dac64f3c797
  have hBridge2 : q11EdgeS002G008082P06AtanP1 = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_ac16fae4b278a96f
  have hBridge3 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge10 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3731505142117888103089 : Int) * (3731505142117888103089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (13924130625652240289728356772125922691341921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P06AtanP1 * (q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (13924130625652240289728356772125922691341921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13924130625652240289728356772125922691341921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (13924130625652240289728356772125922691341921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P06AtanP1 * (q11EdgeS002G008082P06AtanDown ^ 2)) = q11EdgeS002G008082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06AtanDown ^ 2) 1 q11EdgeS002G008082P06AtanP1 q11EdgeS002G008082P06AtanP2 q11EdgeS002G008082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b93db34314d2c036 : q11EdgeS002G008082P06AtanP3 = N3.frac (51957965029142501091562526449537698545195809147583942710595293969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanP3_exact : (q11EdgeS002G008082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P06AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P06AtanP3 = N3.frac (51957965029142501091562526449537698545195809147583942710595293969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b93db34314d2c036
  have hBridge2 : q11EdgeS002G008082P06AtanP2 = N3.frac (13924130625652240289728356772125922691341921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7d432dac64f3c797
  have hBridge3 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge10 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13924130625652240289728356772125922691341921 : Int) * (3731505142117888103089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (51957965029142501091562526449537698545195809147583942710595293969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P06AtanP2 * (q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (51957965029142501091562526449537698545195809147583942710595293969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51957965029142501091562526449537698545195809147583942710595293969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (51957965029142501091562526449537698545195809147583942710595293969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P06AtanP2 * (q11EdgeS002G008082P06AtanDown ^ 2)) = q11EdgeS002G008082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06AtanDown ^ 2) 2 q11EdgeS002G008082P06AtanP2 q11EdgeS002G008082P06AtanP3 q11EdgeS002G008082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c18049d7c2d60039 : q11EdgeS002G008082P06AtanP4 = N3.frac (193881413680226648611556388318914343790416470593547967975700902379872816705975731970241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanP4_exact : (q11EdgeS002G008082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P06AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P06AtanP4 = N3.frac (193881413680226648611556388318914343790416470593547967975700902379872816705975731970241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c18049d7c2d60039
  have hBridge2 : q11EdgeS002G008082P06AtanP3 = N3.frac (51957965029142501091562526449537698545195809147583942710595293969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_b93db34314d2c036
  have hBridge3 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge10 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51957965029142501091562526449537698545195809147583942710595293969 : Int) * (3731505142117888103089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (193881413680226648611556388318914343790416470593547967975700902379872816705975731970241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P06AtanP3 * (q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (193881413680226648611556388318914343790416470593547967975700902379872816705975731970241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (193881413680226648611556388318914343790416470593547967975700902379872816705975731970241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (193881413680226648611556388318914343790416470593547967975700902379872816705975731970241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P06AtanP3 * (q11EdgeS002G008082P06AtanDown ^ 2)) = q11EdgeS002G008082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06AtanDown ^ 2) 3 q11EdgeS002G008082P06AtanP3 q11EdgeS002G008082P06AtanP4 q11EdgeS002G008082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e3ab2717cf7bb6fe : q11EdgeS002G008082P06AtanP5 = N3.frac (723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanP5_exact : (q11EdgeS002G008082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P06AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P06AtanP5 = N3.frac (723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3ab2717cf7bb6fe
  have hBridge2 : q11EdgeS002G008082P06AtanP4 = N3.frac (193881413680226648611556388318914343790416470593547967975700902379872816705975731970241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c18049d7c2d60039
  have hBridge3 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge10 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (193881413680226648611556388318914343790416470593547967975700902379872816705975731970241 : Int) * (3731505142117888103089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P06AtanP4 * (q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P06AtanP4 * (q11EdgeS002G008082P06AtanDown ^ 2)) = q11EdgeS002G008082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06AtanDown ^ 2) 4 q11EdgeS002G008082P06AtanP4 q11EdgeS002G008082P06AtanP5 q11EdgeS002G008082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0a6a85e0c3c5d759 : q11EdgeS002G008082P06AtanP6 = N3.frac (2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanP6_exact : (q11EdgeS002G008082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P06AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P06AtanP6 = N3.frac (2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0a6a85e0c3c5d759
  have hBridge2 : q11EdgeS002G008082P06AtanP5 = N3.frac (723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e3ab2717cf7bb6fe
  have hBridge3 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61086047033 : Int) * (61086047033 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3731505142117888103089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P06AtanDown ^ 2) = (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanDown) := pow_two q11EdgeS002G008082P06AtanDown
  have hBridge10 : (q11EdgeS002G008082P06AtanDown ^ 2) = N3.frac (3731505142117888103089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (723469492108851195102425437667381747934371519910641438420554968151521351471160718028710950972062004088174449 : Int) * (3731505142117888103089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P06AtanP5 * (q11EdgeS002G008082P06AtanDown ^ 2)) = N3.frac (2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P06AtanP5 * (q11EdgeS002G008082P06AtanDown ^ 2)) = q11EdgeS002G008082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P06AtanDown ^ 2) 5 q11EdgeS002G008082P06AtanP5 q11EdgeS002G008082P06AtanP6 q11EdgeS002G008082P06AtanP5_exact hBridge19
def q11EdgeS002G008082P06AtanSeries : QI := ⟨((189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Rat) / (4095 * 2 ^ 507)), ((189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G008082P06AtanShifted : QI := ⟨((189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Rat) / (4095 * 2 ^ 507)), ((189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS002G008082P06AtanPositive : QI := ⟨((47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361 : Rat) / (78105926513671875 * 2 ^ 507)), ((47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327 : Rat) / (78105926513671875 * 2 ^ 507))⟩
def q11EdgeS002G008082P06AtanValue : QI := ⟨((1605435839809 : Rat) / 1099511627776), ((1605435839811 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3c52310e5c06de26 : q11EdgeS002G008082P06AtanSeries.lo = N3.frac (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33e8eead9bfe8d00 : q11EdgeS002G008082P06AtanSeries.hi = N3.frac (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanSeries_exact : atser q11EdgeS002G008082P06AtanRatio = q11EdgeS002G008082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P06AtanRatio q11EdgeS002G008082P06AtanDown q11EdgeS002G008082P06AtanUp q11EdgeS002G008082P06AtanH0 q11EdgeS002G008082P06AtanP6 q11EdgeS002G008082P06AtanSeries
    q11EdgeS002G008082P06AtanDown_exact q11EdgeS002G008082P06AtanUp_exact q11EdgeS002G008082P06AtanH0_exact q11EdgeS002G008082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P06AtanDown = N3.frac (61086047033) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G008082P06AtanUp = N3.frac (122172094067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082P06AtanH0 = N3.frac (791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_54dfb8a75adf1d71
  have hBridge7 : q11EdgeS002G008082P06AtanP6 = N3.frac (2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0a6a85e0c3c5d759
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (61086047033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61086047033 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (61086047033 : Int) * (791099322292139032688353584888740345710623977635036533130727164012172246906473335677078905380153318484407602629251176447 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (48325130409312030316975891517847750830203856105591381771496862278338258859026118935330438914104202357689551091353211826012023831751 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanH0) = N3.frac (48325130409312030316975891517847750830203856105591381771496862278338258859026118935330438914104202357689551091353211826012023831751) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61086047033 : Int) * (2699630129969595104305020459025031060003723448278118110530228536111685787559463144886963813721415204047825648133363406889527772961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (164909733091026589401543020538030296655673295716642065764578632925157176959775011952795164993555419913786769523258345729734809774255391674713 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanP6) = N3.frac (164909733091026589401543020538030296655673295716642065764578632925157176959775011952795164993555419913786769523258345729734809774255391674713) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (164909733091026589401543020538030296655673295716642065764578632925157176959775011952795164993555419913786769523258345729734809774255391674713 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (164909733091026589401543020538030296655673295716642065764578632925157176959775011952795164993555419913786769523258345729734809774255391674713 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanP6) / (13 : Rat)) = N3.frac (164909733091026589401543020538030296655673295716642065764578632925157176959775011952795164993555419913786769523258345729734809774255391674713) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((48325130409312030316975891517847750830203856105591381771496862278338258859026118935330438914104202357689551091353211826012023831751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (164909733091026589401543020538030296655673295716642065764578632925157176959775011952795164993555419913786769523258345729734809774255391674713 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanH0) - ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanP6) / (13 : Rat))) = N3.frac (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((48325130409312030316975891517847750830203856105591381771496862278338258859026118935330438914104202357689551091353211826012023831751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (164909733091026589401543020538030296655673295716642065764578632925157176959775011952795164993555419913786769523258345729734809774255391674713 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (189869868136251452686200421239401127026643584938389131837568125938575856971148386375685959247778025177815577680893149718308807041165732889778862344902465667 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanH0) + ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanP6) / (13 : Rat))) = N3.frac (189869868136251452686200421239401127026643584938389131837568125938575856971148386375685959247778025177815577680893149718308807041165732889778862344902465667) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((122172094067 : Int) * 549755813888 - (61086047033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G008082P06AtanUp - q11EdgeS002G008082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((189869868136251452686200421239401127026643584938389131837568125938575856971148386375685959247778025177815577680893149718308807041165732889778862344902465667 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanH0) + ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P06AtanUp - q11EdgeS002G008082P06AtanDown)) = N3.frac (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082P06AtanSeries.lo = N3.frac (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c52310e5c06de26
  have hBridge52 : q11EdgeS002G008082P06AtanSeries.hi = N3.frac (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33e8eead9bfe8d00
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanH0) - ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanP6) / (13 : Rat))) = q11EdgeS002G008082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanH0) + ((q11EdgeS002G008082P06AtanDown * q11EdgeS002G008082P06AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P06AtanUp - q11EdgeS002G008082P06AtanDown)) = q11EdgeS002G008082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7fe79d213f6a27f7 : q11EdgeS002G008082P06AtanShifted.lo = N3.frac (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8b4bc295b177244f : q11EdgeS002G008082P06AtanShifted.hi = N3.frac (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanShifted_exact : atanS q11EdgeS002G008082P06AtanReduced = q11EdgeS002G008082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P06AtanReduced q11EdgeS002G008082P06AtanRatio q11EdgeS002G008082P06AtanIndex q11EdgeS002G008082P06AtanSeries q11EdgeS002G008082P06AtanShifted
    q11EdgeS002G008082P06AtanIndex_exact q11EdgeS002G008082P06AtanRatio_exact q11EdgeS002G008082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P06AtanSeries.lo = N3.frac (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3c52310e5c06de26
  have hBridge5 : q11EdgeS002G008082P06AtanSeries.hi = N3.frac (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_33e8eead9bfe8d00
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082P06AtanSeries.lo) = N3.frac (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Int) * 1) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Int) * 1 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082P06AtanSeries.hi) = N3.frac (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082P06AtanShifted.lo = N3.frac (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fe79d213f6a27f7
  have hBridge17 : q11EdgeS002G008082P06AtanShifted.hi = N3.frac (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b4bc295b177244f
  have hInt18 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082P06AtanSeries.lo) = q11EdgeS002G008082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082P06AtanSeries.hi) = q11EdgeS002G008082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_ee3c13d43109eae0 : q11EdgeS002G008082P06AtanPositive.lo = N3.frac (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8a3c3fb08cf5a1c7 : q11EdgeS002G008082P06AtanPositive.hi = N3.frac (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G008082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P06AtanPositive_exact : atanP q11EdgeS002G008082P06AtanMagnitude = q11EdgeS002G008082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P06AtanMagnitude q11EdgeS002G008082P06AtanReduced q11EdgeS002G008082P06AtanShifted q11EdgeS002G008082P06AtanPositive
    q11EdgeS002G008082P06AtanReduced_exact q11EdgeS002G008082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P06AtanMagnitude = N3.frac (2335140199309815973867) (259468804950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt7 : (1 : Int) * 259468804950000000000 < (2335140199309815973867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2075671394359815973866 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P06AtanShifted.lo = N3.frac (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fe79d213f6a27f7
  have hBridge24 : q11EdgeS002G008082P06AtanShifted.hi = N3.frac (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8b4bc295b177244f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (189869868137811945888537333859946493317659578105142123706978899481394246589027524226084755660667753387293727048800802462808582446531560460629287824434845827 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361 : Int) * 100000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P06AtanShifted.hi) = N3.frac (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) - (189869868136147559554353074488078154923704625851496057661266641437144172432405537354201300990247764223869637766347464053509154283355999959621081448147396477 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) = (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327 : Int) * 200000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P06AtanShifted.lo) = N3.frac (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P06AtanPositive.lo = N3.frac (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee3c13d43109eae0
  have hBridge46 : q11EdgeS002G008082P06AtanPositive.hi = N3.frac (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a3c3fb08cf5a1c7
  have hInt47 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P06AtanShifted.hi) = q11EdgeS002G008082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) = (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P06AtanShifted.lo) = q11EdgeS002G008082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P06AtanValue_exact : atanI q11EdgeS002G008082P06AtanArgument = q11EdgeS002G008082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P06AtanArgument q11EdgeS002G008082P06AtanMagnitude q11EdgeS002G008082P06AtanPositive q11EdgeS002G008082P06AtanValue
    q11EdgeS002G008082P06AtanMagnitude_exact q11EdgeS002G008082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P06AtanArgument = N3.frac (2335140199309815973867) (259468804950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259468804950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259468804949999999999 rfl
  have hInt7 : (0 : Int) * 259468804950000000000 ≤ (2335140199309815973867 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2335140199309815973867 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P06AtanPositive.lo = N3.frac (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ee3c13d43109eae0
  have hBridge10 : q11EdgeS002G008082P06AtanPositive.hi = N3.frac (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327) (((78105926513671875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8a3c3fb08cf5a1c7
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1605435839809 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) ≤ (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6743007163560973875211954617033387408698296200976343015930806145765514354399546965241726755573353037351978699912236499283087393005457667110070346957831431109205752283136 rfl
  have hInt13 : (47784265800672886008507969893036406427514195256105427539686018308892012934038188845638072795501207044155320843333232417980885919877156200502864945262291343700514181756361 : Int) * 1099511627776 < ((1605435839809 : Int)+1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25982907239111635884807605462334333607725407848209082552755908093379182657995819983603466184061845994710718984419693409854472825635657285412830826085368568890794247716863 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P06AtanPositive.lo) = N3.frac (1605435839809) 1099511627776 := root129_rdn_cert (1605435839809 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1605435839811 : Int)-1) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) < (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8921804235872860294219709943505482820983292588963811613551155253112045803780203056688514770497753936500517509816432031692988059904855960523512767466571564562749170122751 rfl
  have hInt17 : (47784265800704631658661381023503679128908953858459321542673720364222665902576469273368438589187832720059826831271561504749235986728525484848666545952044032835382105590327 : Int) * 1099511627776 ≤ (1605435839811 : Int) * ((78105926513671875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 23804110166799749465799850135862238195440411460221613955135558986032651208615163892156678169137445095562180174515497877444572158736258991999388405576628435437250829877248 rfl
  have hBridge18 : (rup q11EdgeS002G008082P06AtanPositive.hi) = N3.frac (1605435839811) 1099511627776 := root129_rup_cert (1605435839811 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P06AtanValue.lo = N3.frac (1605435839809) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082P06AtanValue.hi = N3.frac (1605435839811) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1605435839809 : Int) * 1099511627776 = (1605435839809 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P06AtanPositive.lo) = q11EdgeS002G008082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1605435839811 : Int) * 1099511627776 = (1605435839811 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P06AtanPositive.hi) = q11EdgeS002G008082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P06 : EV := ⟨⟨((-382578277701 : Rat) / 549755813888), ((-765156555399 : Rat) / 1099511627776)⟩, ⟨((744964677347 : Rat) / 2199023255552), ((744964677349 : Rat) / 2199023255552)⟩, ⟨((1605435839809 : Rat) / 1099511627776), ((1605435839811 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082P06AtU_exact : edge q11EdgeS002G008082P06U q11EdgeS002G008082Y = q11EdgeS002G008082P06 := by
  refine q11Edge082_exact q11EdgeS002G008082P06U q11EdgeS002G008082Y q11EdgeS002G008082P06LogArgument q11EdgeS002G008082P06AtanArgument q11EdgeS002G008082P06LogValue q11EdgeS002G008082P06AtanValue q11EdgeS002G008082P06
    q11EdgeS002G008082P06LogArgument_exact q11EdgeS002G008082P06AtanArgument_exact q11EdgeS002G008082P06LogValue_exact q11EdgeS002G008082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P06U = N3.frac (7005420597929447921601) (5023108504669233245000) := rfl
  have hBridge5 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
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
  have hInt17 : 0 < (5023108504669233245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5023108504669233244999 rfl
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (7005420597929447921601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7005420597929447921601 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P06LogValue.lo = N3.frac (744964677347) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G008082P06LogValue.hi = N3.frac (744964677349) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (744964677347 : Int) * (2199023255552 : Int) = (744964677347 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.lo) = N3.frac (744964677347) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (744964677349 : Int) * (2199023255552 : Int) = (744964677349 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.hi) = N3.frac (744964677349) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P06AtanValue.lo = N3.frac (1605435839809) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082P06AtanValue.hi = N3.frac (1605435839811) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((744964677347 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1454058578205 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1454058578205) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7005420597929447921601 : Int) * (-1454058578205 : Int) * (2209186483385735176670305845248000 : Int) = (-2037258382870662802356748473461241 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2037258382870662802356748473461241) (2209186483385735176670305845248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1605435839809 : Int) * (8629634700725528033868382208 : Int) = (1952627431777222810568203125 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P06AtanValue.lo) = N3.frac (1952627431777222810568203125) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2037258382870662802356748473461241 : Int) * 8629634700725528033868382208 + (1952627431777222810568203125 : Int) * 2209186483385735176670305845248000) * (2209186483385735176670305845248000 : Int) = (-1537385760335693762851288473461241 : Int) * 2209186483385735176670305845248000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P06AtanValue.lo)) = N3.frac (-1537385760335693762851288473461241) (2209186483385735176670305845248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((744964677349 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1454058578203 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1454058578203) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7005420597929447921601 : Int) * (-1454058578203 : Int) * (11045932416928675883351529226240000 : Int) = (-10186291914339303170587883471463003 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.hi) - (1 : Rat))) = N3.frac (-10186291914339303170587883471463003) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1605435839811 : Int) * (8629634700725528033868382208 : Int) = (1952627431779655330614609375 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P06AtanValue.hi) = N3.frac (1952627431779655330614609375) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10186291914339303170587883471463003 : Int) * 8629634700725528033868382208 + (1952627431779655330614609375 : Int) * 11045932416928675883351529226240000) * (11045932416928675883351529226240000 : Int) = (-7686928801661344347401183471463003 : Int) * 11045932416928675883351529226240000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P06AtanValue.hi)) = N3.frac (-7686928801661344347401183471463003) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2209186483385735176670305845248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-765156555402 : Int) * 2209186483385735176670305845248000 ≤ (-1537385760335693762851288473461241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1744764857562423893470481674665984 rfl
  have hInt80 : (-1537385760335693762851288473461241 : Int) * 1099511627776 < ((-765156555402 : Int)+1) * 2209186483385735176670305845248000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 464421625823311283199824170582015 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P06AtanValue.lo))) = N3.frac (-765156555402) 1099511627776 := root129_rdn_cert (-765156555402 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11045932416928675883351529226240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-765156555399 : Int)-1) * 11045932416928675883351529226240000 < (-7686928801661344347401183471463003 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5460509880776636055112821004828671 rfl
  have hInt84 : (-7686928801661344347401183471463003 : Int) * 1099511627776 ≤ (-765156555399 : Int) * 11045932416928675883351529226240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5585422536152039828238708221411328 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P06AtanValue.hi))) = N3.frac (-765156555399) 1099511627776 := root129_rup_cert (-765156555399 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P06.g.lo = N3.frac (-382578277701) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-765156555402 : Int) * 549755813888 = (-382578277701 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P06AtanValue.lo))) = q11EdgeS002G008082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P06.g.hi = N3.frac (-765156555399) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-765156555399 : Int) * 1099511627776 = (-765156555399 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P06AtanValue.hi))) = q11EdgeS002G008082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P06.l.lo = N3.frac (744964677347) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (744964677347 : Int) * 2199023255552 = (744964677347 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.lo) = q11EdgeS002G008082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P06.l.hi = N3.frac (744964677349) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (744964677349 : Int) * 2199023255552 = (744964677349 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P06LogValue.hi) = q11EdgeS002G008082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P06.a.lo = N3.frac (1605435839809) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1605435839809 : Int) * 1099511627776 = (1605435839809 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082P06AtanValue.lo = q11EdgeS002G008082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P06.a.hi = N3.frac (1605435839811) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1605435839811 : Int) * 1099511627776 = (1605435839811 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082P06AtanValue.hi = q11EdgeS002G008082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P06_exact : edge (q11EdgeS002G008082X - pinnedEdge 6) q11EdgeS002G008082Y = q11EdgeS002G008082P06 := by
  rw [q11EdgeS002G008082P06U_exact]
  exact q11EdgeS002G008082P06AtU_exact

end Li2Lean.P0.Q11Data
end
