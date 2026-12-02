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
def q11EdgeS002G008082P08U : Rat := ((5749643471762139610351 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082P08LogArgument : Rat := ((33664316599056620211393579122307974106343201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082P08AtanArgument : Rat := ((5749643471762139610351 : Rat) / 778406414850000000000)
theorem q11EdgeS002G008082P08U_exact : q11EdgeS002G008082X - pinnedEdge 8 = q11EdgeS002G008082P08U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (40 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (5749643471762139610351 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 8) = N3.frac (5749643471762139610351) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P08U = N3.frac (5749643471762139610351) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5749643471762139610351 : Int) * 5023108504669233245000 = (5749643471762139610351 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 8) = q11EdgeS002G008082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P08LogArgument_exact : q11EdgeS002G008082P08U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P08LogArgument := by
  have hBridge1 : q11EdgeS002G008082P08U = N3.frac (5749643471762139610351) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5749643471762139610351 : Int) * (5749643471762139610351 : Int) * (25231619049680380424685904096213230025000000 : Int) = (33058400052376989910871079122307974106343201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082P08U * q11EdgeS002G008082P08U) = N3.frac (33058400052376989910871079122307974106343201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08U ^ 2) = (q11EdgeS002G008082P08U * q11EdgeS002G008082P08U) := pow_two q11EdgeS002G008082P08U
  have hBridge8 : (q11EdgeS002G008082P08U ^ 2) = N3.frac (33058400052376989910871079122307974106343201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((33058400052376989910871079122307974106343201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (33664316599056620211393579122307974106343201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P08U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (33664316599056620211393579122307974106343201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P08LogArgument = N3.frac (33664316599056620211393579122307974106343201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33664316599056620211393579122307974106343201 : Int) * 25231619049680380424685904096213230025000000 = (33664316599056620211393579122307974106343201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082P08U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P08AtanArgument_exact : q11EdgeS002G008082P08U / q11EdgeS002G008082Y = q11EdgeS002G008082P08AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P08U = N3.frac (5749643471762139610351) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5749643471762139610351 : Int) * 1004621700933846649 * (778406414850000000000 : Int) = (5749643471762139610351 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P08U / q11EdgeS002G008082Y) = N3.frac (5749643471762139610351) (778406414850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P08AtanArgument = N3.frac (5749643471762139610351) (778406414850000000000) := rfl
  have hInt10 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5749643471762139610351 : Int) * 778406414850000000000 = (5749643471762139610351 : Int) * 778406414850000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P08U / q11EdgeS002G008082Y) = q11EdgeS002G008082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P08LogK : Int := 1
def q11EdgeS002G008082P08LogDown : Rat := ((733490535603 : Rat) / 1099511627776)
def q11EdgeS002G008082P08LogUp : Rat := ((183372633901 : Rat) / 274877906944)
def q11EdgeS002G008082P08LogY : Rat := ((-366021092173 : Rat) / 1833002163379)
theorem q11EdgeS002G008082P08LogK_exact : logRed q11EdgeS002G008082P08LogArgument = q11EdgeS002G008082P08LogK := by
  have hBridge1 : q11EdgeS002G008082P08LogArgument = N3.frac (33664316599056620211393579122307974106343201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (7468280821171202245758738016424103261896801 : Int) * 33664316599056620211393579122307974106343201 + (-9964266245441537948679828889658994327969646 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P08LogArgument.num = (33664316599056620211393579122307974106343201 : Int) ∧ q11EdgeS002G008082P08LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (7468280821171202245758738016424103261896801) (-9964266245441537948679828889658994327969646) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 33664316599056620211393579122307974106343201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (33664316599056620211393579122307974106343201 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 33664316599056620211393579122307974106343201 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33664316599056620211393579122307974106343201 : Int) * 1 * (25231619049680380424685904096213230025000000 : Int) = (33664316599056620211393579122307974106343201 : Int) * 25231619049680380424685904096213230025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P08LogArgument / pow2z (0 : Int)) = N3.frac (33664316599056620211393579122307974106343201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt41 : (4 : Int) * 25231619049680380424685904096213230025000000 < (33664316599056620211393579122307974106343201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66473598448338935437120982071002219029602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G008082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 33664316599056620211393579122307974106343201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G008082P08LogArgument (0) he hBridge42
theorem q11EdgeS002G008082P08LogDown_exact : rdn (q11EdgeS002G008082P08LogArgument / pow2z q11EdgeS002G008082P08LogK) = q11EdgeS002G008082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogArgument = N3.frac (33664316599056620211393579122307974106343201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50463238099360760849371808192426460050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33664316599056620211393579122307974106343201 : Int) * 1 * (50463238099360760849371808192426460050000000 : Int) = (33664316599056620211393579122307974106343201 : Int) * 25231619049680380424685904096213230025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P08LogArgument / pow2z q11EdgeS002G008082P08LogK) = N3.frac (33664316599056620211393579122307974106343201) (50463238099360760849371808192426460050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50463238099360760849371808192426460050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733490535603 : Int) * 50463238099360760849371808192426460050000000 ≤ (33664316599056620211393579122307974106343201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33520627291054605012022533386489698270350976 rfl
  have hInt18 : (33664316599056620211393579122307974106343201 : Int) * 1099511627776 < ((733490535603 : Int)+1) * 50463238099360760849371808192426460050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16942610808306155837349274805936761779649023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P08LogArgument / pow2z q11EdgeS002G008082P08LogK)) = N3.frac (733490535603) 1099511627776 := root129_rdn_cert (733490535603 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P08LogDown = N3.frac (733490535603) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733490535603 : Int) * 1099511627776 = (733490535603 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P08LogArgument / pow2z q11EdgeS002G008082P08LogK)) = q11EdgeS002G008082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P08LogUp_exact : rup (q11EdgeS002G008082P08LogArgument / pow2z q11EdgeS002G008082P08LogK) = q11EdgeS002G008082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G008082P08LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogArgument = N3.frac (33664316599056620211393579122307974106343201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50463238099360760849371808192426460050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33664316599056620211393579122307974106343201 : Int) * 1 * (50463238099360760849371808192426460050000000 : Int) = (33664316599056620211393579122307974106343201 : Int) * 25231619049680380424685904096213230025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P08LogArgument / pow2z q11EdgeS002G008082P08LogK) = N3.frac (33664316599056620211393579122307974106343201) (50463238099360760849371808192426460050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50463238099360760849371808192426460050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733490535604 : Int)-1) * 50463238099360760849371808192426460050000000 < (33664316599056620211393579122307974106343201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33520627291054605012022533386489698270350975 rfl
  have hInt18 : (33664316599056620211393579122307974106343201 : Int) * 1099511627776 ≤ (733490535604 : Int) * 50463238099360760849371808192426460050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16942610808306155837349274805936761779649024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P08LogArgument / pow2z q11EdgeS002G008082P08LogK)) = N3.frac (733490535604) 1099511627776 := root129_rup_cert (733490535604 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P08LogUp = N3.frac (183372633901) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733490535604 : Int) * 274877906944 = (183372633901 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P08LogArgument / pow2z q11EdgeS002G008082P08LogK)) = q11EdgeS002G008082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P08LogY_exact : logCoordinate q11EdgeS002G008082P08LogDown = q11EdgeS002G008082P08LogY := by
  have hBridge1 : q11EdgeS002G008082P08LogDown = N3.frac (733490535603) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733490535603 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-366021092173 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P08LogDown - (1 : Rat)) = N3.frac (-366021092173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733490535603 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833002163379 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P08LogDown + (1 : Rat)) = N3.frac (1833002163379) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-366021092173 : Int) * 1099511627776 * (1833002163379 : Int) = (-366021092173 : Int) * 1099511627776 * (1833002163379 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P08LogDown - (1 : Rat)) / (q11EdgeS002G008082P08LogDown + (1 : Rat))) = N3.frac (-366021092173) (1833002163379) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P08LogDown = ((q11EdgeS002G008082P08LogDown - (1 : Rat)) / (q11EdgeS002G008082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P08LogDown = N3.frac (-366021092173) (1833002163379) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt23 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-366021092173 : Int) * 1833002163379 = (-366021092173 : Int) * 1833002163379 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P08LogDown = q11EdgeS002G008082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P08LogH0 : Rat := ((136714595102496128465947508790191087755127590235494969372237159022681578907463602187276716173728479717317637509561210889638628 : Rat) / 134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315)
def q11EdgeS002G008082P08LogH1 : Rat := ((13710683060640186003895121940888109803359768768396576739747637105779214518563878897764877910862185897 : Rat) / 40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715)
def q11EdgeS002G008082P08LogH2 : Rat := ((2459799734616098461648173641261213983521609668231554592089182709255757711648 : Rat) / 11947813063865071489667646457404574844479969926125379295752046018322961902115)
def q11EdgeS002G008082P08LogH3 : Rat := ((104853873164872545470057308102122837838113058465405 : Rat) / 711201165357142008275230348142750372038441614787503)
def q11EdgeS002G008082P08LogH4 : Rat := ((3469509927246607104766492 : Rat) / 30239072378568847878278769)
def q11EdgeS002G008082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P08LogP1 : Rat := ((133971439915515761861929 : Rat) / 3359896930952094208697641)
def q11EdgeS002G008082P08LogP2 : Rat := ((17948346713036649925817005109290290468859601041 : Rat) / 11288907386621301718654449970519847175213358964881)
def q11EdgeS002G008082P08LogP3 : Rat := ((2404565853248434365448745136907888096123419285783183221741194266668089 : Rat) / 37929565282111338062436972880649443950730063257540886653181098470866545721)
def q11EdgeS002G008082P08LogP4 : Rat := ((322143149731373515520140018202731573376770607651877734366754011314708163939709268325688283681 : Rat) / 127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161)
def q11EdgeS002G008082P08LogP5 : Rat := ((43157981628431704475641884261585485066206461908250176021081568795363710061640333339880361976519161780686772905880649 : Rat) / 428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201)
def q11EdgeS002G008082P08LogP6 : Rat := ((5781936942608371192801270789752956096037582059593221968227033692332983231772809957068502117508988434030554421253792702810984228401690911921 : Rat) / 1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841)
theorem q11EdgeS002G008082P08LogH6_exact : hsum (q11EdgeS002G008082P08LogY ^ 2) 6 0 = q11EdgeS002G008082P08LogH6 := by
  have hBridge1 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt2 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge6 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge8 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P08LogH5_exact : hsum (q11EdgeS002G008082P08LogY ^ 2) 5 1 = q11EdgeS002G008082P08LogH5 := by
  have hBridge1 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt2 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge6 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge8 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133971439915515761861929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3359896930952094208697641 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH6)) = q11EdgeS002G008082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 5 0 q11EdgeS002G008082P08LogH6 q11EdgeS002G008082P08LogH5 q11EdgeS002G008082P08LogH6_exact hBridge32
theorem q11EdgeS002G008082P08LogH4_exact : hsum (q11EdgeS002G008082P08LogY ^ 2) 4 2 = q11EdgeS002G008082P08LogH4 := by
  have hBridge1 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt2 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge6 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge8 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogH4 = N3.frac (3469509927246607104766492) (30239072378568847878278769) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133971439915515761861929 : Int) * (1 : Int) * (3359896930952094208697641 : Int) = (12179221810501432896539 : Int) * 3359896930952094208697641 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH5) = N3.frac (12179221810501432896539) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30239072378568847878278769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3359896930952094208697641 + (12179221810501432896539 : Int) * 9) * (30239072378568847878278769 : Int) = (3469509927246607104766492 : Int) * 9 * 3359896930952094208697641 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH5)) = N3.frac (3469509927246607104766492) (30239072378568847878278769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30239072378568847878278769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30239072378568847878278769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3469509927246607104766492 : Int) * 30239072378568847878278769 = (3469509927246607104766492 : Int) * 30239072378568847878278769 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH5)) = q11EdgeS002G008082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 4 1 q11EdgeS002G008082P08LogH5 q11EdgeS002G008082P08LogH4 q11EdgeS002G008082P08LogH5_exact hBridge32
theorem q11EdgeS002G008082P08LogH3_exact : hsum (q11EdgeS002G008082P08LogY ^ 2) 3 3 = q11EdgeS002G008082P08LogH3 := by
  have hBridge1 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt2 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge6 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge8 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogH3 = N3.frac (104853873164872545470057308102122837838113058465405) (711201165357142008275230348142750372038441614787503) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P08LogH4 = N3.frac (3469509927246607104766492) (30239072378568847878278769) := rfl
  have hInt19 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30239072378568847878278769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101600166479591715467890049734678624576920230683929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133971439915515761861929 : Int) * (3469509927246607104766492 : Int) * (101600166479591715467890049734678624576920230683929 : Int) = (464815240754404286023894052492030465884689683068 : Int) * 3359896930952094208697641 * 30239072378568847878278769 := rfl
  have hBridge23 : ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH4) = N3.frac (464815240754404286023894052492030465884689683068) (101600166479591715467890049734678624576920230683929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101600166479591715467890049734678624576920230683929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (711201165357142008275230348142750372038441614787503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101600166479591715467890049734678624576920230683929 + (464815240754404286023894052492030465884689683068 : Int) * 7) * (711201165357142008275230348142750372038441614787503 : Int) = (104853873164872545470057308102122837838113058465405 : Int) * 7 * 101600166479591715467890049734678624576920230683929 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH4)) = N3.frac (104853873164872545470057308102122837838113058465405) (711201165357142008275230348142750372038441614787503) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (711201165357142008275230348142750372038441614787503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (711201165357142008275230348142750372038441614787503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (104853873164872545470057308102122837838113058465405 : Int) * 711201165357142008275230348142750372038441614787503 = (104853873164872545470057308102122837838113058465405 : Int) * 711201165357142008275230348142750372038441614787503 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH4)) = q11EdgeS002G008082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 3 2 q11EdgeS002G008082P08LogH4 q11EdgeS002G008082P08LogH3 q11EdgeS002G008082P08LogH4_exact hBridge32
theorem q11EdgeS002G008082P08LogH2_exact : hsum (q11EdgeS002G008082P08LogY ^ 2) 2 4 = q11EdgeS002G008082P08LogH2 := by
  have hBridge1 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt2 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge6 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge8 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogH2 = N3.frac (2459799734616098461648173641261213983521609668231554592089182709255757711648) (11947813063865071489667646457404574844479969926125379295752046018322961902115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P08LogH3 = N3.frac (104853873164872545470057308102122837838113058465405) (711201165357142008275230348142750372038441614787503) := rfl
  have hInt19 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (711201165357142008275230348142750372038441614787503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2389562612773014297933529291480914968895993985225075859150409203664592380423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133971439915515761861929 : Int) * (104853873164872545470057308102122837838113058465405 : Int) * (2389562612773014297933529291480914968895993985225075859150409203664592380423 : Int) = (14047424368616832742928869956059802925123136601295746587754701118233066245 : Int) * 3359896930952094208697641 * 711201165357142008275230348142750372038441614787503 := rfl
  have hBridge23 : ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH3) = N3.frac (14047424368616832742928869956059802925123136601295746587754701118233066245) (2389562612773014297933529291480914968895993985225075859150409203664592380423) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2389562612773014297933529291480914968895993985225075859150409203664592380423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11947813063865071489667646457404574844479969926125379295752046018322961902115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2389562612773014297933529291480914968895993985225075859150409203664592380423 + (14047424368616832742928869956059802925123136601295746587754701118233066245 : Int) * 5) * (11947813063865071489667646457404574844479969926125379295752046018322961902115 : Int) = (2459799734616098461648173641261213983521609668231554592089182709255757711648 : Int) * 5 * 2389562612773014297933529291480914968895993985225075859150409203664592380423 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH3)) = N3.frac (2459799734616098461648173641261213983521609668231554592089182709255757711648) (11947813063865071489667646457404574844479969926125379295752046018322961902115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11947813063865071489667646457404574844479969926125379295752046018322961902115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11947813063865071489667646457404574844479969926125379295752046018322961902115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2459799734616098461648173641261213983521609668231554592089182709255757711648 : Int) * 11947813063865071489667646457404574844479969926125379295752046018322961902115 = (2459799734616098461648173641261213983521609668231554592089182709255757711648 : Int) * 11947813063865071489667646457404574844479969926125379295752046018322961902115 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH3)) = q11EdgeS002G008082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 2 3 q11EdgeS002G008082P08LogH3 q11EdgeS002G008082P08LogH2 q11EdgeS002G008082P08LogH3_exact hBridge32
theorem q11EdgeS002G008082P08LogH1_exact : hsum (q11EdgeS002G008082P08LogY ^ 2) 1 5 = q11EdgeS002G008082P08LogH1 := by
  have hBridge1 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt2 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge6 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge8 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogH1 = N3.frac (13710683060640186003895121940888109803359768768396576739747637105779214518563878897764877910862185897) (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P08LogH2 = N3.frac (2459799734616098461648173641261213983521609668231554592089182709255757711648) (11947813063865071489667646457404574844479969926125379295752046018322961902115) := rfl
  have hInt19 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11947813063865071489667646457404574844479969926125379295752046018322961902115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133971439915515761861929 : Int) * (2459799734616098461648173641261213983521609668231554592089182709255757711648 : Int) * (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 : Int) = (329542912350322251537520285866310748648662313195558796868012550211640785601993549889143272771048992 : Int) * 3359896930952094208697641 * 11947813063865071489667646457404574844479969926125379295752046018322961902115 := rfl
  have hBridge23 : ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH2) = N3.frac (329542912350322251537520285866310748648662313195558796868012550211640785601993549889143272771048992) (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 + (329542912350322251537520285866310748648662313195558796868012550211640785601993549889143272771048992 : Int) * 3) * (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 : Int) = (13710683060640186003895121940888109803359768768396576739747637105779214518563878897764877910862185897 : Int) * 3 * 40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH2)) = N3.frac (13710683060640186003895121940888109803359768768396576739747637105779214518563878897764877910862185897) (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13710683060640186003895121940888109803359768768396576739747637105779214518563878897764877910862185897 : Int) * 40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 = (13710683060640186003895121940888109803359768768396576739747637105779214518563878897764877910862185897 : Int) * 40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH2)) = q11EdgeS002G008082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 1 4 q11EdgeS002G008082P08LogH2 q11EdgeS002G008082P08LogH1 q11EdgeS002G008082P08LogH2_exact hBridge32
theorem q11EdgeS002G008082P08LogH0_exact : hsum (q11EdgeS002G008082P08LogY ^ 2) 0 6 = q11EdgeS002G008082P08LogH0 := by
  have hBridge1 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt2 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge6 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge8 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P08LogH0 = N3.frac (136714595102496128465947508790191087755127590235494969372237159022681578907463602187276716173728479717317637509561210889638628) (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P08LogH1 = N3.frac (13710683060640186003895121940888109803359768768396576739747637105779214518563878897764877910862185897) (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715) := rfl
  have hInt19 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133971439915515761861929 : Int) * (13710683060640186003895121940888109803359768768396576739747637105779214518563878897764877910862185897 : Int) * (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 : Int) = (1836839951859236428078933467813379418397408678471573763980626278371286510904931250247725384347819749413263523446955645015313 : Int) * 3359896930952094208697641 * 40143420444869591257072804965065397164133319365603053828638873666702721198885656043627203914273410715 := rfl
  have hBridge23 : ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH1) = N3.frac (1836839951859236428078933467813379418397408678471573763980626278371286510904931250247725384347819749413263523446955645015313) (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 + (1836839951859236428078933467813379418397408678471573763980626278371286510904931250247725384347819749413263523446955645015313 : Int) * 1) * (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 : Int) = (136714595102496128465947508790191087755127590235494969372237159022681578907463602187276716173728479717317637509561210889638628 : Int) * 1 * 134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH1)) = N3.frac (136714595102496128465947508790191087755127590235494969372237159022681578907463602187276716173728479717317637509561210889638628) (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (136714595102496128465947508790191087755127590235494969372237159022681578907463602187276716173728479717317637509561210889638628 : Int) * 134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 = (136714595102496128465947508790191087755127590235494969372237159022681578907463602187276716173728479717317637509561210889638628 : Int) * 134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P08LogY ^ 2) * q11EdgeS002G008082P08LogH1)) = q11EdgeS002G008082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 0 5 q11EdgeS002G008082P08LogH1 q11EdgeS002G008082P08LogH0 q11EdgeS002G008082P08LogH1_exact hBridge32
theorem q11EdgeS002G008082P08LogP0_exact : (q11EdgeS002G008082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P08LogP0 := by
  have hBridge1 : q11EdgeS002G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P08LogP1_exact : (q11EdgeS002G008082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P08LogP1 := by
  have hBridge1 : q11EdgeS002G008082P08LogP1 = N3.frac (133971439915515761861929) (3359896930952094208697641) := rfl
  have hBridge2 : q11EdgeS002G008082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt4 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge8 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge10 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133971439915515761861929 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1 * 3359896930952094208697641 := rfl
  have hBridge15 : (q11EdgeS002G008082P08LogP0 * (q11EdgeS002G008082P08LogY ^ 2)) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133971439915515761861929 : Int) * 3359896930952094208697641 = (133971439915515761861929 : Int) * 3359896930952094208697641 := rfl
  have hBridge19 : (q11EdgeS002G008082P08LogP0 * (q11EdgeS002G008082P08LogY ^ 2)) = q11EdgeS002G008082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 0 q11EdgeS002G008082P08LogP0 q11EdgeS002G008082P08LogP1 q11EdgeS002G008082P08LogP0_exact hBridge19
theorem q11EdgeS002G008082P08LogP2_exact : (q11EdgeS002G008082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P08LogP2 := by
  have hBridge1 : q11EdgeS002G008082P08LogP2 = N3.frac (17948346713036649925817005109290290468859601041) (11288907386621301718654449970519847175213358964881) := rfl
  have hBridge2 : q11EdgeS002G008082P08LogP1 = N3.frac (133971439915515761861929) (3359896930952094208697641) := rfl
  have hBridge3 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt4 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge8 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge10 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge9.trans hBridge8
  have hInt11 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11288907386621301718654449970519847175213358964881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133971439915515761861929 : Int) * (133971439915515761861929 : Int) * (11288907386621301718654449970519847175213358964881 : Int) = (17948346713036649925817005109290290468859601041 : Int) * 3359896930952094208697641 * 3359896930952094208697641 := rfl
  have hBridge15 : (q11EdgeS002G008082P08LogP1 * (q11EdgeS002G008082P08LogY ^ 2)) = N3.frac (17948346713036649925817005109290290468859601041) (11288907386621301718654449970519847175213358964881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11288907386621301718654449970519847175213358964881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11288907386621301718654449970519847175213358964881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17948346713036649925817005109290290468859601041 : Int) * 11288907386621301718654449970519847175213358964881 = (17948346713036649925817005109290290468859601041 : Int) * 11288907386621301718654449970519847175213358964881 := rfl
  have hBridge19 : (q11EdgeS002G008082P08LogP1 * (q11EdgeS002G008082P08LogY ^ 2)) = q11EdgeS002G008082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 1 q11EdgeS002G008082P08LogP1 q11EdgeS002G008082P08LogP2 q11EdgeS002G008082P08LogP1_exact hBridge19
theorem q11EdgeS002G008082P08LogP3_exact : (q11EdgeS002G008082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P08LogP3 := by
  have hBridge1 : q11EdgeS002G008082P08LogP3 = N3.frac (2404565853248434365448745136907888096123419285783183221741194266668089) (37929565282111338062436972880649443950730063257540886653181098470866545721) := rfl
  have hBridge2 : q11EdgeS002G008082P08LogP2 = N3.frac (17948346713036649925817005109290290468859601041) (11288907386621301718654449970519847175213358964881) := rfl
  have hBridge3 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt4 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge8 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge10 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge9.trans hBridge8
  have hInt11 : (11288907386621301718654449970519847175213358964881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37929565282111338062436972880649443950730063257540886653181098470866545721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17948346713036649925817005109290290468859601041 : Int) * (133971439915515761861929 : Int) * (37929565282111338062436972880649443950730063257540886653181098470866545721 : Int) = (2404565853248434365448745136907888096123419285783183221741194266668089 : Int) * 11288907386621301718654449970519847175213358964881 * 3359896930952094208697641 := rfl
  have hBridge15 : (q11EdgeS002G008082P08LogP2 * (q11EdgeS002G008082P08LogY ^ 2)) = N3.frac (2404565853248434365448745136907888096123419285783183221741194266668089) (37929565282111338062436972880649443950730063257540886653181098470866545721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37929565282111338062436972880649443950730063257540886653181098470866545721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37929565282111338062436972880649443950730063257540886653181098470866545721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2404565853248434365448745136907888096123419285783183221741194266668089 : Int) * 37929565282111338062436972880649443950730063257540886653181098470866545721 = (2404565853248434365448745136907888096123419285783183221741194266668089 : Int) * 37929565282111338062436972880649443950730063257540886653181098470866545721 := rfl
  have hBridge19 : (q11EdgeS002G008082P08LogP2 * (q11EdgeS002G008082P08LogY ^ 2)) = q11EdgeS002G008082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 2 q11EdgeS002G008082P08LogP2 q11EdgeS002G008082P08LogP3 q11EdgeS002G008082P08LogP2_exact hBridge19
theorem q11EdgeS002G008082P08LogP4_exact : (q11EdgeS002G008082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P08LogP4 := by
  have hBridge1 : q11EdgeS002G008082P08LogP4 = N3.frac (322143149731373515520140018202731573376770607651877734366754011314708163939709268325688283681) (127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161) := rfl
  have hBridge2 : q11EdgeS002G008082P08LogP3 = N3.frac (2404565853248434365448745136907888096123419285783183221741194266668089) (37929565282111338062436972880649443950730063257540886653181098470866545721) := rfl
  have hBridge3 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt4 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge8 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge10 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge9.trans hBridge8
  have hInt11 : (37929565282111338062436972880649443950730063257540886653181098470866545721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2404565853248434365448745136907888096123419285783183221741194266668089 : Int) * (133971439915515761861929 : Int) * (127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161 : Int) = (322143149731373515520140018202731573376770607651877734366754011314708163939709268325688283681 : Int) * 37929565282111338062436972880649443950730063257540886653181098470866545721 * 3359896930952094208697641 := rfl
  have hBridge15 : (q11EdgeS002G008082P08LogP3 * (q11EdgeS002G008082P08LogY ^ 2)) = N3.frac (322143149731373515520140018202731573376770607651877734366754011314708163939709268325688283681) (127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (322143149731373515520140018202731573376770607651877734366754011314708163939709268325688283681 : Int) * 127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161 = (322143149731373515520140018202731573376770607651877734366754011314708163939709268325688283681 : Int) * 127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161 := rfl
  have hBridge19 : (q11EdgeS002G008082P08LogP3 * (q11EdgeS002G008082P08LogY ^ 2)) = q11EdgeS002G008082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 3 q11EdgeS002G008082P08LogP3 q11EdgeS002G008082P08LogP4 q11EdgeS002G008082P08LogP3_exact hBridge19
theorem q11EdgeS002G008082P08LogP5_exact : (q11EdgeS002G008082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P08LogP5 := by
  have hBridge1 : q11EdgeS002G008082P08LogP5 = N3.frac (43157981628431704475641884261585485066206461908250176021081568795363710061640333339880361976519161780686772905880649) (428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201) := rfl
  have hBridge2 : q11EdgeS002G008082P08LogP4 = N3.frac (322143149731373515520140018202731573376770607651877734366754011314708163939709268325688283681) (127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161) := rfl
  have hBridge3 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt4 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge8 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge10 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge9.trans hBridge8
  have hInt11 : (127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (322143149731373515520140018202731573376770607651877734366754011314708163939709268325688283681 : Int) * (133971439915515761861929 : Int) * (428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201 : Int) = (43157981628431704475641884261585485066206461908250176021081568795363710061640333339880361976519161780686772905880649 : Int) * 127439429983712988117691444333540943378201013859057313741710710053024511742494146170245091791344161 * 3359896930952094208697641 := rfl
  have hBridge15 : (q11EdgeS002G008082P08LogP4 * (q11EdgeS002G008082P08LogY ^ 2)) = N3.frac (43157981628431704475641884261585485066206461908250176021081568795363710061640333339880361976519161780686772905880649) (428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43157981628431704475641884261585485066206461908250176021081568795363710061640333339880361976519161780686772905880649 : Int) * 428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201 = (43157981628431704475641884261585485066206461908250176021081568795363710061640333339880361976519161780686772905880649 : Int) * 428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201 := rfl
  have hBridge19 : (q11EdgeS002G008082P08LogP4 * (q11EdgeS002G008082P08LogY ^ 2)) = q11EdgeS002G008082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 4 q11EdgeS002G008082P08LogP4 q11EdgeS002G008082P08LogP5 q11EdgeS002G008082P08LogP4_exact hBridge19
theorem q11EdgeS002G008082P08LogP6_exact : (q11EdgeS002G008082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P08LogP6 := by
  have hBridge1 : q11EdgeS002G008082P08LogP6 = N3.frac (5781936942608371192801270789752956096037582059593221968227033692332983231772809957068502117508988434030554421253792702810984228401690911921) (1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841) := rfl
  have hBridge2 : q11EdgeS002G008082P08LogP5 = N3.frac (43157981628431704475641884261585485066206461908250176021081568795363710061640333339880361976519161780686772905880649) (428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201) := rfl
  have hBridge3 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hInt4 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge8 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge10 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge9.trans hBridge8
  have hInt11 : (428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43157981628431704475641884261585485066206461908250176021081568795363710061640333339880361976519161780686772905880649 : Int) * (133971439915515761861929 : Int) * (1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841 : Int) = (5781936942608371192801270789752956096037582059593221968227033692332983231772809957068502117508988434030554421253792702810984228401690911921 : Int) * 428183349684561562024979604198024470910254544625471097169068357918445372687487844244536478696446539580648806305124619824201 * 3359896930952094208697641 := rfl
  have hBridge15 : (q11EdgeS002G008082P08LogP5 * (q11EdgeS002G008082P08LogY ^ 2)) = N3.frac (5781936942608371192801270789752956096037582059593221968227033692332983231772809957068502117508988434030554421253792702810984228401690911921) (1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5781936942608371192801270789752956096037582059593221968227033692332983231772809957068502117508988434030554421253792702810984228401690911921 : Int) * 1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841 = (5781936942608371192801270789752956096037582059593221968227033692332983231772809957068502117508988434030554421253792702810984228401690911921 : Int) * 1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841 := rfl
  have hBridge19 : (q11EdgeS002G008082P08LogP5 * (q11EdgeS002G008082P08LogY ^ 2)) = q11EdgeS002G008082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08LogY ^ 2) 5 q11EdgeS002G008082P08LogP5 q11EdgeS002G008082P08LogP6 q11EdgeS002G008082P08LogP5_exact hBridge19
def q11EdgeS002G008082P08LogPositive : QI := ⟨((317033719315 : Rat) / 1099511627776), ((158516861497 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082P08LogPositive_exact : logPos q11EdgeS002G008082P08LogArgument q11EdgeS002G008082P08LogK = q11EdgeS002G008082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P08LogArgument q11EdgeS002G008082P08LogK q11EdgeS002G008082P08LogDown q11EdgeS002G008082P08LogUp q11EdgeS002G008082P08LogY q11EdgeS002G008082P08LogH0 q11EdgeS002G008082P08LogP6 q11EdgeS002G008082P08LogPositive
    q11EdgeS002G008082P08LogDown_exact q11EdgeS002G008082P08LogUp_exact q11EdgeS002G008082P08LogY_exact q11EdgeS002G008082P08LogH0_exact q11EdgeS002G008082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P08LogDown = N3.frac (733490535603) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P08LogUp = N3.frac (183372633901) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G008082P08LogY = N3.frac (-366021092173) (1833002163379) := rfl
  have hBridge7 : q11EdgeS002G008082P08LogH0 = N3.frac (136714595102496128465947508790191087755127590235494969372237159022681578907463602187276716173728479717317637509561210889638628) (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315) := rfl
  have hBridge8 : q11EdgeS002G008082P08LogP6 = N3.frac (5781936942608371192801270789752956096037582059593221968227033692332983231772809957068502117508988434030554421253792702810984228401690911921) (1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733490535603 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733490535602 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833002163379 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833002163378 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-366021092173 : Int) * 1 < (0 : Int) * 1833002163379 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366021092172 rfl
  have hBridge16 : q11EdgeS002G008082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082P08LogY) = N3.frac (366021092173) (1833002163379) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-366021092173) (1833002163379))
  have hInt18 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-366021092173 : Int) * (136714595102496128465947508790191087755127590235494969372237159022681578907463602187276716173728479717317637509561210889638628 : Int) * (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 : Int) = (-50040425415405109819610222206674259849502687358961478960873429129856592790917907773831815338481031755687479983205706139821911589849258644 : Int) * 1833002163379 * 134877755150636892037868575322377708336730181557023395608256532744310292396558670937028990789380659967904373986114255244623315 := rfl
  have hBridge22 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0) = N3.frac (-50040425415405109819610222206674259849502687358961478960873429129856592790917907773831815338481031755687479983205706139821911589849258644) (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-50040425415405109819610222206674259849502687358961478960873429129856592790917907773831815338481031755687479983205706139821911589849258644 : Int) * (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 : Int) = (-100080850830810219639220444413348519699005374717922957921746858259713185581835815547663630676962063511374959966411412279643823179698517288 : Int) * 1 * 247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) = N3.frac (-100080850830810219639220444413348519699005374717922957921746858259713185581835815547663630676962063511374959966411412279643823179698517288) (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2637052086273427980715425703935911192929842283248292297877033548597300402245211325662249031277730836382468856953097412481833075807239694107936932329343598412739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (366021092173 : Int) * (5781936942608371192801270789752956096037582059593221968227033692332983231772809957068502117508988434030554421253792702810984228401690911921 : Int) * (2637052086273427980715425703935911192929842283248292297877033548597300402245211325662249031277730836382468856953097412481833075807239694107936932329343598412739 : Int) = (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333 : Int) * 1833002163379 * 1438651922489945748139161505938260577043978929853900168835973918383459260095745051276277002867902154404350225763398991099556524735267195226583409841 := rfl
  have hBridge32 : ((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) = N3.frac (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333) (2637052086273427980715425703935911192929842283248292297877033548597300402245211325662249031277730836382468856953097412481833075807239694107936932329343598412739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833002163379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-366021092173 : Int) * (-366021092173 : Int) * (3359896930952094208697641 : Int) = (133971439915515761861929 : Int) * 1833002163379 * 1833002163379 := rfl
  have hBridge37 : (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) = N3.frac (133971439915515761861929) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082P08LogY ^ 2) = (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogY) := pow_two q11EdgeS002G008082P08LogY
  have hBridge39 : (q11EdgeS002G008082P08LogY ^ 2) = N3.frac (133971439915515761861929) (3359896930952094208697641) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3359896930952094208697641 - (133971439915515761861929 : Int) * 1) * (3359896930952094208697641 : Int) = (3225925491036578446835712 : Int) * 1 * 3359896930952094208697641 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2)) = N3.frac (3225925491036578446835712) (3359896930952094208697641) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2637052086273427980715425703935911192929842283248292297877033548597300402245211325662249031277730836382468856953097412481833075807239694107936932329343598412739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3359896930952094208697641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2531903127126590601742842799280865173457086335933783284559956403563366354675487865338609443051881714769582383407686927557635839538339811116877210158650724712448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3225925491036578446835712 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333 : Int) * 3359896930952094208697641 * (2531903127126590601742842799280865173457086335933783284559956403563366354675487865338609443051881714769582383407686927557635839538339811116877210158650724712448 : Int) = (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333 : Int) * 2637052086273427980715425703935911192929842283248292297877033548597300402245211325662249031277730836382468856953097412481833075807239694107936932329343598412739 * (3225925491036578446835712 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))) = N3.frac (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333) (2531903127126590601742842799280865173457086335933783284559956403563366354675487865338609443051881714769582383407686927557635839538339811116877210158650724712448) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2531903127126590601742842799280865173457086335933783284559956403563366354675487865338609443051881714769582383407686927557635839538339811116877210158650724712448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333 : Int) * (1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224 : Int) = (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333 : Int) * 1 * 2531903127126590601742842799280865173457086335933783284559956403563366354675487865338609443051881714769582383407686927557635839538339811116877210158650724712448 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2)))) = N3.frac (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333) (1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS002G008082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G008082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS002G008082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((183372633901 : Int) * 1099511627776 - (733490535603 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G008082P08LogUp - q11EdgeS002G008082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733490535603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733490535603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733490535603 : Int) = (1 : Int) * 1099511627776 * (733490535603 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082P08LogUp - q11EdgeS002G008082P08LogDown) / q11EdgeS002G008082P08LogDown) = N3.frac (1) (733490535603) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-100080850830810219639220444413348519699005374717922957921746858259713185581835815547663630676962063511374959966411412279643823179698517288 : Int) * 1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224 - (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333 : Int) * 247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385) * (18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360 : Int) = (-7686984980786092114344883550221129898242606616359980636629853467442333276150127518895896370543708528444564139601846346903148884078125656879522184120614856886163 : Int) * 247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 * 1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) = N3.frac (-7686984980786092114344883550221129898242606616359980636629853467442333276150127518895896370543708528444564139601846346903148884078125656879522184120614856886163) (18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1810958237976973487193233584843300705044569732618653739376036932632946744925132655147511560715590749814211642795338817280032043126826151216180713290203136000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7686984980786092114344883550221129898242606616359980636629853467442333276150127518895896370543708528444564139601846346903148884078125656879522184120614856886163 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360) * (1810958237976973487193233584843300705044569732618653739376036932632946744925132655147511560715590749814211642795338817280032043126826151216180713290203136000000000000000000000 : Int) = (522172582087916929697517460892105627454393270416205918420993766753858745320913973783815466320093460960170584524065841037828422980338896735737833057868433461892121652352559837 : Int) * 18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) + ((q11EdgeS002G008082P08LogK : Rat) * L2.lo)) = N3.frac (522172582087916929697517460892105627454393270416205918420993766753858745320913973783815466320093460960170584524065841037828422980338896735737833057868433461892121652352559837) (1810958237976973487193233584843300705044569732618653739376036932632946744925132655147511560715590749814211642795338817280032043126826151216180713290203136000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-100080850830810219639220444413348519699005374717922957921746858259713185581835815547663630676962063511374959966411412279643823179698517288 : Int) * 1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224 + (2116310874608932443401711889807699247126994063106421876918475576491787378884779095491382386427803132768288489720027129101414054460664593741292765494333 : Int) * 247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385) * (18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360 : Int) = (-7686984917296765876076910248169773204011629202550158743437197159888065981396506152352523505802236935610470156553191655302335011035704023059584371881831892056173 : Int) * 247231216982820483135101958557998951731390706601027330801650792114730317816148098402275113195775814660711498221544119569265933252942581385 * 1265951563563295300871421399640432586728543167966891642279978201781683177337743932669304721525940857384791191703843463778817919769169905558438605079325362356224 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) = N3.frac (-7686984917296765876076910248169773204011629202550158743437197159888065981396506152352523505802236935610470156553191655302335011035704023059584371881831892056173) (18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733490535603 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2712753350492775644724474427800926971561163931357624947742810432389321094295165570005652974698444694395981125079664565240324113791078369053797010884268633620480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7686984917296765876076910248169773204011629202550158743437197159888065981396506152352523505802236935610470156553191655302335011035704023059584371881831892056173 : Int) * 733490535603 + (1 : Int) * 18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360) * (2712753350492775644724474427800926971561163931357624947742810432389321094295165570005652974698444694395981125079664565240324113791078369053797010884268633620480 : Int) = (-1098140702467268137428377349672695890230534360621131751792645384899878983935201737178397360568039663800520741775016884300824869549593032379228152930051022585579 : Int) * 18989273453449429513071320994606488800928147519503374634199673026725247660066158990039570822889112860771867875557651956682268796537548583376579076189880435343360 * 733490535603 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) + ((q11EdgeS002G008082P08LogUp - q11EdgeS002G008082P08LogDown) / q11EdgeS002G008082P08LogDown)) = N3.frac (-1098140702467268137428377349672695890230534360621131751792645384899878983935201737178397360568039663800520741775016884300824869549593032379228152930051022585579) (2712753350492775644724474427800926971561163931357624947742810432389321094295165570005652974698444694395981125079664565240324113791078369053797010884268633620480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2712753350492775644724474427800926971561163931357624947742810432389321094295165570005652974698444694395981125079664565240324113791078369053797010884268633620480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (258708319710996212456176226406185815006367104659807677053719561804706677846447522163930222959370107116315948970762688182861720446689450173740101898600448000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1098140702467268137428377349672695890230534360621131751792645384899878983935201737178397360568039663800520741775016884300824869549593032379228152930051022585579 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2712753350492775644724474427800926971561163931357624947742810432389321094295165570005652974698444694395981125079664565240324113791078369053797010884268633620480) * (258708319710996212456176226406185815006367104659807677053719561804706677846447522163930222959370107116315948970762688182861720446689450173740101898600448000000000000000000000 : Int) = (74596084020742838411471122560360957558197514564052312497062458587913862508693993996446077596774513381258785062227057088837847432502344295192959959461617500139733895077872389 : Int) * 2712753350492775644724474427800926971561163931357624947742810432389321094295165570005652974698444694395981125079664565240324113791078369053797010884268633620480 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) + ((q11EdgeS002G008082P08LogUp - q11EdgeS002G008082P08LogDown) / q11EdgeS002G008082P08LogDown)) + ((q11EdgeS002G008082P08LogK : Rat) * L2.hi)) = N3.frac (74596084020742838411471122560360957558197514564052312497062458587913862508693993996446077596774513381258785062227057088837847432502344295192959959461617500139733895077872389) (258708319710996212456176226406185815006367104659807677053719561804706677846447522163930222959370107116315948970762688182861720446689450173740101898600448000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1810958237976973487193233584843300705044569732618653739376036932632946744925132655147511560715590749814211642795338817280032043126826151216180713290203136000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317033719315 : Int) * 1810958237976973487193233584843300705044569732618653739376036932632946744925132655147511560715590749814211642795338817280032043126826151216180713290203136000000000000000000000 ≤ (522172582087916929697517460892105627454393270416205918420993766753858745320913973783815466320093460960170584524065841037828422980338896735737833057868433461892121652352559837 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1503738140769215227219245569268054781815844830554263997657698345033739929930663236986287595761504932706538537419440028435288622566695594281113722575381702888377846220311232512 rfl
  have hInt115 : (522172582087916929697517460892105627454393270416205918420993766753858745320913973783815466320093460960170584524065841037828422980338896735737833057868433461892121652352559837 : Int) * 1099511627776 < ((317033719315 : Int)+1) * 1810958237976973487193233584843300705044569732618653739376036932632946744925132655147511560715590749814211642795338817280032043126826151216180713290203136000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307220097207758259973988015575245923228724902064389741718338587599206814994469418161223964954085817107673105375898788844743420560130556935066990714821433111622153779688767487 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) + ((q11EdgeS002G008082P08LogK : Rat) * L2.lo))) = N3.frac (317033719315) 1099511627776 := root129_rdn_cert (317033719315 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (258708319710996212456176226406185815006367104659807677053719561804706677846447522163930222959370107116315948970762688182861720446689450173740101898600448000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317033722994 : Int)-1) * 258708319710996212456176226406185815006367104659807677053719561804706677846447522163930222959370107116315948970762688182861720446689450173740101898600448000000000000000000000 < (74596084020742838411471122560360957558197514564052312497062458587913862508693993996446077596774513381258785062227057088837847432502344295192959959461617500139733895077872389 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121766174587602122709707682517268300853718540758441122839041299021658760076516095558280141779291859004683450152764260507447494666603668946746224554825858432552264708195876863 rfl
  have hInt119 : (74596084020742838411471122560360957558197514564052312497062458587913862508693993996446077596774513381258785062227057088837847432502344295192959959461617500139733895077872389 : Int) * 1099511627776 ≤ (317033722994 : Int) * 258708319710996212456176226406185815006367104659807677053719561804706677846447522163930222959370107116315948970762688182861720446689450173740101898600448000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136942145123394089746468543888917514152648563901366554214678262783047917769931426605650081180078248111632498817998427675414225780085781226993877343774589567447735291804123136 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) + ((q11EdgeS002G008082P08LogUp - q11EdgeS002G008082P08LogDown) / q11EdgeS002G008082P08LogDown)) + ((q11EdgeS002G008082P08LogK : Rat) * L2.hi))) = N3.frac (317033722994) 1099511627776 := root129_rup_cert (317033722994 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082P08LogPositive.lo = N3.frac (317033719315) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G008082P08LogPositive.hi = N3.frac (158516861497) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317033719315 : Int) * 1099511627776 = (317033719315 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) + ((q11EdgeS002G008082P08LogK : Rat) * L2.lo))) = q11EdgeS002G008082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317033722994 : Int) * 549755813888 = (158516861497 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082P08LogY * q11EdgeS002G008082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P08LogY) * q11EdgeS002G008082P08LogP6) / ((1 : Rat) - (q11EdgeS002G008082P08LogY ^ 2))))) + ((q11EdgeS002G008082P08LogUp - q11EdgeS002G008082P08LogDown) / q11EdgeS002G008082P08LogDown)) + ((q11EdgeS002G008082P08LogK : Rat) * L2.hi))) = q11EdgeS002G008082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082P08LogValue : QI := ⟨((317033719315 : Rat) / 1099511627776), ((158516861497 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082P08LogValue_exact : logI q11EdgeS002G008082P08LogArgument = q11EdgeS002G008082P08LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P08LogArgument q11EdgeS002G008082P08LogK q11EdgeS002G008082P08LogPositive q11EdgeS002G008082P08LogValue q11EdgeS002G008082P08LogK_exact q11EdgeS002G008082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P08LogArgument = N3.frac (33664316599056620211393579122307974106343201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (33664316599056620211393579122307974106343201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33664316599056620211393579122307974106343200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P08LogPositive.lo = N3.frac (317033719315) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G008082P08LogPositive.hi = N3.frac (158516861497) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G008082P08LogValue.lo = N3.frac (317033719315) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G008082P08LogValue.hi = N3.frac (158516861497) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317033719315 : Int) * 1099511627776 = (317033719315 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G008082P08LogPositive.lo = q11EdgeS002G008082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158516861497 : Int) * 549755813888 = (158516861497 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G008082P08LogPositive.hi = q11EdgeS002G008082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P08AtanMagnitude : Rat := ((5749643471762139610351 : Rat) / 778406414850000000000)
def q11EdgeS002G008082P08AtanReduced : Rat := ((778406414850000000000 : Rat) / 5749643471762139610351)
def q11EdgeS002G008082P08AtanRatio : Rat := ((-2636017812362139610351 : Rat) / 23776980301898558441404)
def q11EdgeS002G008082P08AtanDown : Rat := ((-121896565457 : Rat) / 1099511627776)
def q11EdgeS002G008082P08AtanUp : Rat := ((-7618535341 : Rat) / 68719476736)
def q11EdgeS002G008082P08AtanIndex : Nat := 1
theorem q11EdgeS002G008082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P08AtanArgument = q11EdgeS002G008082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P08AtanArgument = N3.frac (5749643471762139610351) (778406414850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (0 : Int) * 778406414850000000000 ≤ (5749643471762139610351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5749643471762139610351 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P08AtanMagnitude = N3.frac (5749643471762139610351) (778406414850000000000) := rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5749643471762139610351 : Int) * 778406414850000000000 = (5749643471762139610351 : Int) * 778406414850000000000 := rfl
  have hBridge11 : q11EdgeS002G008082P08AtanArgument = q11EdgeS002G008082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P08AtanMagnitude = q11EdgeS002G008082P08AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P08AtanMagnitude = N3.frac (5749643471762139610351) (778406414850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (1 : Int) * 778406414850000000000 < (5749643471762139610351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4971237056912139610350 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 778406414850000000000 * (5749643471762139610351 : Int) = (778406414850000000000 : Int) * 1 * (5749643471762139610351 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P08AtanMagnitude) = N3.frac (778406414850000000000) (5749643471762139610351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P08AtanReduced = N3.frac (778406414850000000000) (5749643471762139610351) := rfl
  have hInt14 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (778406414850000000000 : Int) * 5749643471762139610351 = (778406414850000000000 : Int) * 5749643471762139610351 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P08AtanMagnitude) = q11EdgeS002G008082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P08AtanIndex_exact : atIdx q11EdgeS002G008082P08AtanReduced = q11EdgeS002G008082P08AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P08AtanReduced = N3.frac (778406414850000000000) (5749643471762139610351) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5749643471762139610351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5749643471762139610350 rfl
  have hInt12 : (1 : Int) * 5749643471762139610351 ≤ (778406414850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 477607847037860389649 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G008082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5749643471762139610351 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5749643471762139610350 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (778406414850000000000 : Int) * 8 < (3 : Int) * 5749643471762139610351 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11021679096486418831052 rfl
  have hBridge25 : q11EdgeS002G008082P08AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS002G008082P08AtanIndex]
theorem q11EdgeS002G008082P08AtanRatio_exact : (q11EdgeS002G008082P08AtanReduced - (q11EdgeS002G008082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P08AtanReduced * ((q11EdgeS002G008082P08AtanIndex : Rat) / 4)) = q11EdgeS002G008082P08AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P08AtanReduced = N3.frac (778406414850000000000) (5749643471762139610351) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS002G008082P08AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS002G008082P08AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS002G008082P08AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22998573887048558441404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((778406414850000000000 : Int) * 4 - (1 : Int) * 5749643471762139610351) * (22998573887048558441404 : Int) = (-2636017812362139610351 : Int) * 5749643471762139610351 * 4 := rfl
  have hBridge16 : (q11EdgeS002G008082P08AtanReduced - ((q11EdgeS002G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2636017812362139610351) (22998573887048558441404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778406414850000000000 : Int) * (1 : Int) * (5749643471762139610351 : Int) = (194601603712500000000 : Int) * 5749643471762139610351 * 4 := rfl
  have hBridge22 : (q11EdgeS002G008082P08AtanReduced * ((q11EdgeS002G008082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (194601603712500000000) (5749643471762139610351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5749643471762139610351 + (194601603712500000000 : Int) * 1) * (5749643471762139610351 : Int) = (5944245075474639610351 : Int) * 1 * 5749643471762139610351 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P08AtanReduced * ((q11EdgeS002G008082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5944245075474639610351) (5749643471762139610351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (22998573887048558441404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5749643471762139610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23776980301898558441404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5944245075474639610351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2636017812362139610351 : Int) * 5749643471762139610351 * (23776980301898558441404 : Int) = (-2636017812362139610351 : Int) * 22998573887048558441404 * (5944245075474639610351 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P08AtanReduced - ((q11EdgeS002G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P08AtanReduced * ((q11EdgeS002G008082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2636017812362139610351) (23776980301898558441404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P08AtanRatio = N3.frac (-2636017812362139610351) (23776980301898558441404) := rfl
  have hInt35 : (23776980301898558441404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (23776980301898558441404 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2636017812362139610351 : Int) * 23776980301898558441404 = (-2636017812362139610351 : Int) * 23776980301898558441404 := rfl
  have hBridge38 : ((q11EdgeS002G008082P08AtanReduced - ((q11EdgeS002G008082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P08AtanReduced * ((q11EdgeS002G008082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P08AtanDown_exact : rdn q11EdgeS002G008082P08AtanRatio = q11EdgeS002G008082P08AtanDown := by
  have hBridge1 : q11EdgeS002G008082P08AtanRatio = N3.frac (-2636017812362139610351) (23776980301898558441404) := rfl
  have hInt2 : 0 < (23776980301898558441404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-121896565457 : Int) * 23776980301898558441404 ≤ (-2636017812362139610351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23350591855348196272252 rfl
  have hInt4 : (-2636017812362139610351 : Int) * 1099511627776 < ((-121896565457 : Int)+1) * 23776980301898558441404 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 426388446550362169151 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P08AtanRatio) = N3.frac (-121896565457) 1099511627776 := root129_rdn_cert (-121896565457 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121896565457 : Int) * 1099511627776 = (-121896565457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P08AtanRatio) = q11EdgeS002G008082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P08AtanUp_exact : rup q11EdgeS002G008082P08AtanRatio = q11EdgeS002G008082P08AtanUp := by
  have hBridge1 : q11EdgeS002G008082P08AtanRatio = N3.frac (-2636017812362139610351) (23776980301898558441404) := rfl
  have hInt2 : 0 < (23776980301898558441404 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-121896565456 : Int)-1) * 23776980301898558441404 < (-2636017812362139610351 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23350591855348196272251 rfl
  have hInt4 : (-2636017812362139610351 : Int) * 1099511627776 ≤ (-121896565456 : Int) * 23776980301898558441404 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 426388446550362169152 rfl
  have hBridge5 : (rup q11EdgeS002G008082P08AtanRatio) = N3.frac (-121896565456) 1099511627776 := root129_rup_cert (-121896565456 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P08AtanUp = N3.frac (-7618535341) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-121896565456 : Int) * 68719476736 = (-7618535341 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P08AtanRatio) = q11EdgeS002G008082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P08AtanH0 : Rat := ((8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G008082P08AtanH1 : Rat := ((2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G008082P08AtanH2 : Rat := ((1213777263334812700390326664416288490047748591430579648060934637052580466213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G008082P08AtanH3 : Rat := ((143319408580133154771036847640358146437526601117439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G008082P08AtanH4 : Rat := ((13164455061729006751198295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P08AtanP1 : Rat := ((14858772670212685618849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082P08AtanP2 : Rat := ((220783125265059423421356351286125182104084801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082P08AtanP3 : Rat := ((3280566267732608862287623097448326506503194507884278765831460014049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082P08AtanP4 : Rat := ((48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082P08AtanP5 : Rat := ((724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082P08AtanP6 : Rat := ((10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082P08AtanH6_exact : hsum (-q11EdgeS002G008082P08AtanDown ^ 2) 6 0 = q11EdgeS002G008082P08AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge8 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (-14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P08AtanH5_exact : hsum (-q11EdgeS002G008082P08AtanDown ^ 2) 5 1 = q11EdgeS002G008082P08AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge8 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (-14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-14858772670212685618849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH6)) = q11EdgeS002G008082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P08AtanDown ^ 2) 5 0 q11EdgeS002G008082P08AtanH6 q11EdgeS002G008082P08AtanH5 q11EdgeS002G008082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_74de515697be69ac : q11EdgeS002G008082P08AtanH4 = N3.frac (13164455061729006751198295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanH4_exact : hsum (-q11EdgeS002G008082P08AtanDown ^ 2) 4 2 = q11EdgeS002G008082P08AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge8 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (-14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P08AtanH4 = N3.frac (13164455061729006751198295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74de515697be69ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-14858772670212685618849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-14858772670212685618849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH5) = N3.frac (-14858772670212685618849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-14858772670212685618849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13164455061729006751198295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH5)) = N3.frac (13164455061729006751198295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13164455061729006751198295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13164455061729006751198295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH5)) = q11EdgeS002G008082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P08AtanDown ^ 2) 4 1 q11EdgeS002G008082P08AtanH5 q11EdgeS002G008082P08AtanH4 q11EdgeS002G008082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9e73cea20322cfca : q11EdgeS002G008082P08AtanH3 = N3.frac (143319408580133154771036847640358146437526601117439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanH3_exact : hsum (-q11EdgeS002G008082P08AtanDown ^ 2) 3 3 = q11EdgeS002G008082P08AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge8 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (-14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P08AtanH3 = N3.frac (143319408580133154771036847640358146437526601117439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e73cea20322cfca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P08AtanH4 = N3.frac (13164455061729006751198295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_74de515697be69ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-14858772670212685618849 : Int) * (13164455061729006751198295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-195607645089462018732564399793410358344388662455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH4) = N3.frac (-195607645089462018732564399793410358344388662455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-195607645089462018732564399793410358344388662455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143319408580133154771036847640358146437526601117439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH4)) = N3.frac (143319408580133154771036847640358146437526601117439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143319408580133154771036847640358146437526601117439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143319408580133154771036847640358146437526601117439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH4)) = q11EdgeS002G008082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P08AtanDown ^ 2) 3 2 q11EdgeS002G008082P08AtanH4 q11EdgeS002G008082P08AtanH3 q11EdgeS002G008082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_940a668ec0738389 : q11EdgeS002G008082P08AtanH2 = N3.frac (1213777263334812700390326664416288490047748591430579648060934637052580466213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanH2_exact : hsum (-q11EdgeS002G008082P08AtanDown ^ 2) 2 4 = q11EdgeS002G008082P08AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge8 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (-14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P08AtanH2 = N3.frac (1213777263334812700390326664416288490047748591430579648060934637052580466213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_940a668ec0738389
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P08AtanH3 = N3.frac (143319408580133154771036847640358146437526601117439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9e73cea20322cfca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-14858772670212685618849 : Int) * (143319408580133154771036847640358146437526601117439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2129550511321528002179700719710808284139549820844857983467692088641007711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH3) = N3.frac (-2129550511321528002179700719710808284139549820844857983467692088641007711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2129550511321528002179700719710808284139549820844857983467692088641007711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213777263334812700390326664416288490047748591430579648060934637052580466213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH3)) = N3.frac (1213777263334812700390326664416288490047748591430579648060934637052580466213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213777263334812700390326664416288490047748591430579648060934637052580466213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213777263334812700390326664416288490047748591430579648060934637052580466213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH3)) = q11EdgeS002G008082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P08AtanDown ^ 2) 2 3 q11EdgeS002G008082P08AtanH3 q11EdgeS002G008082P08AtanH2 q11EdgeS002G008082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4d8d202df379c00c : q11EdgeS002G008082P08AtanH1 = N3.frac (2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanH1_exact : hsum (-q11EdgeS002G008082P08AtanDown ^ 2) 1 5 = q11EdgeS002G008082P08AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge8 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (-14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P08AtanH1 = N3.frac (2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d8d202df379c00c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P08AtanH2 = N3.frac (1213777263334812700390326664416288490047748591430579648060934637052580466213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_940a668ec0738389
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14858772670212685618849 : Int) * (1213777263334812700390326664416288490047748591430579648060934637052580466213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18035240428164860980525894450269030369231698030241214263593614970363876490484450080518880840448837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH2) = N3.frac (-18035240428164860980525894450269030369231698030241214263593614970363876490484450080518880840448837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18035240428164860980525894450269030369231698030241214263593614970363876490484450080518880840448837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH2)) = N3.frac (2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH2)) = q11EdgeS002G008082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P08AtanDown ^ 2) 1 4 q11EdgeS002G008082P08AtanH2 q11EdgeS002G008082P08AtanH1 q11EdgeS002G008082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aa94c7e46dad260c : q11EdgeS002G008082P08AtanH0 = N3.frac (8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanH0_exact : hsum (-q11EdgeS002G008082P08AtanDown ^ 2) 0 6 = q11EdgeS002G008082P08AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge8 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (-14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P08AtanH0 = N3.frac (8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa94c7e46dad260c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P08AtanH1 = N3.frac (2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d8d202df379c00c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-14858772670212685618849 : Int) * (2449029786060486284185724176175563661996892025291692735025239442064299906786155385196002329571296443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-36389576853652373981996600192213647691185657309868358432744376211038668266007522279648428480696198132342329646846687454107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH1) = N3.frac (-36389576853652373981996600192213647691185657309868358432744376211038668266007522279648428480696198132342329646846687454107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-36389576853652373981996600192213647691185657309868358432744376211038668266007522279648428480696198132342329646846687454107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH1)) = N3.frac (8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P08AtanDown ^ 2)) * q11EdgeS002G008082P08AtanH1)) = q11EdgeS002G008082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P08AtanDown ^ 2) 0 5 q11EdgeS002G008082P08AtanH1 q11EdgeS002G008082P08AtanH0 q11EdgeS002G008082P08AtanH1_exact hBridge33
theorem q11EdgeS002G008082P08AtanP0_exact : (q11EdgeS002G008082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P08AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_94b85501f72aaeec : q11EdgeS002G008082P08AtanP1 = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanP1_exact : (q11EdgeS002G008082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P08AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P08AtanP1 = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94b85501f72aaeec
  have hBridge2 : q11EdgeS002G008082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge10 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (14858772670212685618849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P08AtanP0 * (q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14858772670212685618849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (14858772670212685618849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P08AtanP0 * (q11EdgeS002G008082P08AtanDown ^ 2)) = q11EdgeS002G008082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08AtanDown ^ 2) 0 q11EdgeS002G008082P08AtanP0 q11EdgeS002G008082P08AtanP1 q11EdgeS002G008082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_9f5eaf6c0b8d96a7 : q11EdgeS002G008082P08AtanP2 = N3.frac (220783125265059423421356351286125182104084801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanP2_exact : (q11EdgeS002G008082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P08AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P08AtanP2 = N3.frac (220783125265059423421356351286125182104084801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f5eaf6c0b8d96a7
  have hBridge2 : q11EdgeS002G008082P08AtanP1 = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94b85501f72aaeec
  have hBridge3 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge10 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14858772670212685618849 : Int) * (14858772670212685618849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (220783125265059423421356351286125182104084801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P08AtanP1 * (q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (220783125265059423421356351286125182104084801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (220783125265059423421356351286125182104084801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (220783125265059423421356351286125182104084801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P08AtanP1 * (q11EdgeS002G008082P08AtanDown ^ 2)) = q11EdgeS002G008082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08AtanDown ^ 2) 1 q11EdgeS002G008082P08AtanP1 q11EdgeS002G008082P08AtanP2 q11EdgeS002G008082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f5609dbfd00f69b9 : q11EdgeS002G008082P08AtanP3 = N3.frac (3280566267732608862287623097448326506503194507884278765831460014049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanP3_exact : (q11EdgeS002G008082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P08AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P08AtanP3 = N3.frac (3280566267732608862287623097448326506503194507884278765831460014049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5609dbfd00f69b9
  have hBridge2 : q11EdgeS002G008082P08AtanP2 = N3.frac (220783125265059423421356351286125182104084801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9f5eaf6c0b8d96a7
  have hBridge3 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge10 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (220783125265059423421356351286125182104084801 : Int) * (14858772670212685618849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3280566267732608862287623097448326506503194507884278765831460014049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P08AtanP2 * (q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (3280566267732608862287623097448326506503194507884278765831460014049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3280566267732608862287623097448326506503194507884278765831460014049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3280566267732608862287623097448326506503194507884278765831460014049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P08AtanP2 * (q11EdgeS002G008082P08AtanDown ^ 2)) = q11EdgeS002G008082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08AtanDown ^ 2) 2 q11EdgeS002G008082P08AtanP2 q11EdgeS002G008082P08AtanP3 q11EdgeS002G008082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4a32425ae68307f7 : q11EdgeS002G008082P08AtanP4 = N3.frac (48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanP4_exact : (q11EdgeS002G008082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P08AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P08AtanP4 = N3.frac (48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a32425ae68307f7
  have hBridge2 : q11EdgeS002G008082P08AtanP3 = N3.frac (3280566267732608862287623097448326506503194507884278765831460014049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f5609dbfd00f69b9
  have hBridge3 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge10 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3280566267732608862287623097448326506503194507884278765831460014049 : Int) * (14858772670212685618849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P08AtanP3 * (q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P08AtanP3 * (q11EdgeS002G008082P08AtanDown ^ 2)) = q11EdgeS002G008082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08AtanDown ^ 2) 3 q11EdgeS002G008082P08AtanP3 q11EdgeS002G008082P08AtanP4 q11EdgeS002G008082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_26f19572a12894c2 : q11EdgeS002G008082P08AtanP5 = N3.frac (724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanP5_exact : (q11EdgeS002G008082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P08AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P08AtanP5 = N3.frac (724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26f19572a12894c2
  have hBridge2 : q11EdgeS002G008082P08AtanP4 = N3.frac (48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4a32425ae68307f7
  have hBridge3 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge10 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48745188401806920697586991895558845568380307377280062995302613721937991269951209799209601 : Int) * (14858772670212685618849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P08AtanP4 * (q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P08AtanP4 * (q11EdgeS002G008082P08AtanDown ^ 2)) = q11EdgeS002G008082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08AtanDown ^ 2) 4 q11EdgeS002G008082P08AtanP4 q11EdgeS002G008082P08AtanP5 q11EdgeS002G008082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_916255094bf1de5d : q11EdgeS002G008082P08AtanP6 = N3.frac (10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanP6_exact : (q11EdgeS002G008082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P08AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P08AtanP6 = N3.frac (10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_916255094bf1de5d
  have hBridge2 : q11EdgeS002G008082P08AtanP5 = N3.frac (724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_26f19572a12894c2
  have hBridge3 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-121896565457 : Int) * (-121896565457 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (14858772670212685618849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P08AtanDown ^ 2) = (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanDown) := pow_two q11EdgeS002G008082P08AtanDown
  have hBridge10 : (q11EdgeS002G008082P08AtanDown ^ 2) = N3.frac (14858772670212685618849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (724293673229137052439312332323618625060519208068135365791602465471644845096127209278785339414585797019747369249 : Int) * (14858772670212685618849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P08AtanP5 * (q11EdgeS002G008082P08AtanDown ^ 2)) = N3.frac (10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P08AtanP5 * (q11EdgeS002G008082P08AtanDown ^ 2)) = q11EdgeS002G008082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P08AtanDown ^ 2) 5 q11EdgeS002G008082P08AtanP5 q11EdgeS002G008082P08AtanP6 q11EdgeS002G008082P08AtanP5_exact hBridge19
def q11EdgeS002G008082P08AtanSeries : QI := ⟨((-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033 : Rat) / (45045 * 2 ^ 520)), ((-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G008082P08AtanShifted : QI := ⟨((1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G008082P08AtanPositive : QI := ⟨((21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G008082P08AtanValue : QI := ⟨((1579152748121 : Rat) / 1099511627776), ((1579152748123 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7f9465ed12d8836d : q11EdgeS002G008082P08AtanSeries.lo = N3.frac (-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91b8d1950f76bd34 : q11EdgeS002G008082P08AtanSeries.hi = N3.frac (-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanSeries_exact : atser q11EdgeS002G008082P08AtanRatio = q11EdgeS002G008082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P08AtanRatio q11EdgeS002G008082P08AtanDown q11EdgeS002G008082P08AtanUp q11EdgeS002G008082P08AtanH0 q11EdgeS002G008082P08AtanP6 q11EdgeS002G008082P08AtanSeries
    q11EdgeS002G008082P08AtanDown_exact q11EdgeS002G008082P08AtanUp_exact q11EdgeS002G008082P08AtanH0_exact q11EdgeS002G008082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P08AtanDown = N3.frac (-121896565457) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P08AtanUp = N3.frac (-7618535341) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G008082P08AtanH0 = N3.frac (8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_aa94c7e46dad260c
  have hBridge7 : q11EdgeS002G008082P08AtanP6 = N3.frac (10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_916255094bf1de5d
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-121896565457 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121896565456 rfl
  have hBridge11 : q11EdgeS002G008082P08AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-121896565457 : Int) * (8911106250717485889175763330798222496861244914843391113525490294202305342022347217112072720634981387793062161238723377093733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1086233246384865871904387282630585872647896717808715815773712045685249500724127820307483562895826083341093702507905932339022319058980981 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanH0) = N3.frac (-1086233246384865871904387282630585872647896717808715815773712045685249500724127820307483562895826083341093702507905932339022319058980981) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G008082P08AtanDown) = N3.frac (121896565457) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-121896565457) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (121896565457 : Int) * (10762115036985059130588765315300432929968466278262912298929938393485585039396949438616196570488807035007609352117590493932363277374401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1311864860061613236242828942205330466268339446634172265301963586438493039140790171050398608754967781228647143883487231204747281571171718592666257 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G008082P08AtanDown) * q11EdgeS002G008082P08AtanP6) = N3.frac (1311864860061613236242828942205330466268339446634172265301963586438493039140790171050398608754967781228647143883487231204747281571171718592666257) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1311864860061613236242828942205330466268339446634172265301963586438493039140790171050398608754967781228647143883487231204747281571171718592666257 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1311864860061613236242828942205330466268339446634172265301963586438493039140790171050398608754967781228647143883487231204747281571171718592666257 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G008082P08AtanDown) * q11EdgeS002G008082P08AtanP6) / (13 : Rat)) = N3.frac (1311864860061613236242828942205330466268339446634172265301963586438493039140790171050398608754967781228647143883487231204747281571171718592666257) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1086233246384865871904387282630585872647896717808715815773712045685249500724127820307483562895826083341093702507905932339022319058980981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1311864860061613236242828942205330466268339446634172265301963586438493039140790171050398608754967781228647143883487231204747281571171718592666257 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanH0) - (((-q11EdgeS002G008082P08AtanDown) * q11EdgeS002G008082P08AtanP6) / (13 : Rat))) = N3.frac (-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1086233246384865871904387282630585872647896717808715815773712045685249500724127820307483562895826083341093702507905932339022319058980981 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1311864860061613236242828942205330466268339446634172265301963586438493039140790171050398608754967781228647143883487231204747281571171718592666257 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17071280429815738681354198616982181362689029391218030994001837646388668962793832306997727198756499209012735425339993686769998367834358166441341313623026825522023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanH0) + (((-q11EdgeS002G008082P08AtanDown) * q11EdgeS002G008082P08AtanP6) / (13 : Rat))) = N3.frac (-17071280429815738681354198616982181362689029391218030994001837646388668962793832306997727198756499209012735425339993686769998367834358166441341313623026825522023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7618535341 : Int) * 1099511627776 - (-121896565457 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G008082P08AtanUp - q11EdgeS002G008082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-17071280429815738681354198616982181362689029391218030994001837646388668962793832306997727198756499209012735425339993686769998367834358166441341313623026825522023 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanH0) + (((-q11EdgeS002G008082P08AtanDown) * q11EdgeS002G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P08AtanUp - q11EdgeS002G008082P08AtanDown)) = N3.frac (-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G008082P08AtanSeries.lo = N3.frac (-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9465ed12d8836d
  have hBridge53 : q11EdgeS002G008082P08AtanSeries.hi = N3.frac (-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91b8d1950f76bd34
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanH0) - (((-q11EdgeS002G008082P08AtanDown) * q11EdgeS002G008082P08AtanP6) / (13 : Rat))) = q11EdgeS002G008082P08AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G008082P08AtanDown * q11EdgeS002G008082P08AtanH0) + (((-q11EdgeS002G008082P08AtanDown) * q11EdgeS002G008082P08AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P08AtanUp - q11EdgeS002G008082P08AtanDown)) = q11EdgeS002G008082P08AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9321b92909666c8e : q11EdgeS002G008082P08AtanShifted.lo = N3.frac (1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4cf8f9d8045cd23 : q11EdgeS002G008082P08AtanShifted.hi = N3.frac (1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanShifted_exact : atanS q11EdgeS002G008082P08AtanReduced = q11EdgeS002G008082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P08AtanReduced q11EdgeS002G008082P08AtanRatio q11EdgeS002G008082P08AtanIndex q11EdgeS002G008082P08AtanSeries q11EdgeS002G008082P08AtanShifted
    q11EdgeS002G008082P08AtanIndex_exact q11EdgeS002G008082P08AtanRatio_exact q11EdgeS002G008082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G008082P08AtanSeries.lo = N3.frac (-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7f9465ed12d8836d
  have hBridge9 : q11EdgeS002G008082P08AtanSeries.hi = N3.frac (-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91b8d1950f76bd34
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17071280429824829904834425596709344167258512331349270586367012460187211570447851063758972874641878471371407352063908211477110934346607065102629533632874002683033 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS002G008082P08AtanSeries.lo) = N3.frac (1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-17071280429675119517905214746919597315472996214975585390665494020898218237547507437022590856398180020600240429499099282657634606506032712376867772811404984544103 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS002G008082P08AtanSeries.hi) = N3.frac (1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G008082P08AtanShifted.lo = N3.frac (1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9321b92909666c8e
  have hBridge21 : q11EdgeS002G008082P08AtanShifted.hi = N3.frac (1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4cf8f9d8045cd23
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS002G008082P08AtanSeries.lo) = q11EdgeS002G008082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS002G008082P08AtanSeries.hi) = q11EdgeS002G008082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G008082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_efe158f7f7e77b42 : q11EdgeS002G008082P08AtanPositive.lo = N3.frac (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a2aa54fb1ffebb8 : q11EdgeS002G008082P08AtanPositive.hi = N3.frac (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P08AtanPositive_exact : atanP q11EdgeS002G008082P08AtanMagnitude = q11EdgeS002G008082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P08AtanMagnitude q11EdgeS002G008082P08AtanReduced q11EdgeS002G008082P08AtanShifted q11EdgeS002G008082P08AtanPositive
    q11EdgeS002G008082P08AtanReduced_exact q11EdgeS002G008082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P08AtanMagnitude = N3.frac (5749643471762139610351) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (1 : Int) * 778406414850000000000 < (5749643471762139610351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4971237056912139610350 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P08AtanShifted.lo = N3.frac (1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9321b92909666c8e
  have hBridge24 : q11EdgeS002G008082P08AtanShifted.hi = N3.frac (1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4cf8f9d8045cd23
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1984163277017518636906013052423143091832775827290012838530512147412807798604058978845087386663233937639746517036702609511430848667443322678904121421197914041148580437518473033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P08AtanShifted.hi) = N3.frac (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1984163277003241141785160042208306001684147989358541342599514284369599817011259102321555014098932840948707658472477970644202470353691757892370391794454954602875398798383753399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P08AtanShifted.lo) = N3.frac (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P08AtanPositive.lo = N3.frac (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efe158f7f7e77b42
  have hBridge46 : q11EdgeS002G008082P08AtanPositive.hi = N3.frac (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a2aa54fb1ffebb8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P08AtanShifted.hi) = q11EdgeS002G008082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P08AtanShifted.lo) = q11EdgeS002G008082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P08AtanValue_exact : atanI q11EdgeS002G008082P08AtanArgument = q11EdgeS002G008082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P08AtanArgument q11EdgeS002G008082P08AtanMagnitude q11EdgeS002G008082P08AtanPositive q11EdgeS002G008082P08AtanValue
    q11EdgeS002G008082P08AtanMagnitude_exact q11EdgeS002G008082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P08AtanArgument = N3.frac (5749643471762139610351) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (0 : Int) * 778406414850000000000 ≤ (5749643471762139610351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5749643471762139610351 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P08AtanPositive.lo = N3.frac (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efe158f7f7e77b42
  have hBridge10 : q11EdgeS002G008082P08AtanPositive.hi = N3.frac (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a2aa54fb1ffebb8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1579152748121 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6686671841859382806175964887737317700077169689178945796587438377661759073026878314679829473077433769133702769031283221449286222701428738235890671556157046472957197164899991552 rfl
  have hInt13 : (21177209701442978293066955575442255365096656986641913719357270179259809355580642673763518561036653413846930308961150484898798366792288772728199650557417030102336339294627539127 : Int) * 1099511627776 < ((1579152748121 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 8058316151408788247298448101622602681082694407222039547640047589927275612877978217791860657804601506752466299621311118411732909409512014772827680970187145527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P08AtanPositive.lo) = N3.frac (1579152748121) 1099511627776 := root129_rdn_cert (1579152748121 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1579152748123 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7639955830545631605725948779834728007263067955929384100539007167296975732242998238352989840149976307887110084737994830676767622629277549643496843949656819613317128443444330495 rfl
  have hInt17 : (21177209701457255788261533525623433310512656889520184817194067362785022263894579980124996107030478793200327618179785300145457590449303309214038475844714693305653112696393979721 : Int) * 1099511627776 ≤ (1579152748123 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7105032162722539447748464209525192373896796140471601243688478800292058953661858294118700290732058967999058983914599509184251509481663203365221508576687372386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS002G008082P08AtanPositive.hi) = N3.frac (1579152748123) 1099511627776 := root129_rup_cert (1579152748123 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P08AtanValue.lo = N3.frac (1579152748121) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082P08AtanValue.hi = N3.frac (1579152748123) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1579152748121 : Int) * 1099511627776 = (1579152748121 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P08AtanPositive.lo) = q11EdgeS002G008082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1579152748123 : Int) * 1099511627776 = (1579152748123 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P08AtanPositive.hi) = q11EdgeS002G008082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P08 : EV := ⟨⟨((-832385323237 : Rat) / 1099511627776), ((-416192660565 : Rat) / 549755813888)⟩, ⟨((317033719315 : Rat) / 2199023255552), ((158516861497 : Rat) / 1099511627776)⟩, ⟨((1579152748121 : Rat) / 1099511627776), ((1579152748123 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082P08AtU_exact : edge q11EdgeS002G008082P08U q11EdgeS002G008082Y = q11EdgeS002G008082P08 := by
  refine q11Edge082_exact q11EdgeS002G008082P08U q11EdgeS002G008082Y q11EdgeS002G008082P08LogArgument q11EdgeS002G008082P08AtanArgument q11EdgeS002G008082P08LogValue q11EdgeS002G008082P08AtanValue q11EdgeS002G008082P08
    q11EdgeS002G008082P08LogArgument_exact q11EdgeS002G008082P08AtanArgument_exact q11EdgeS002G008082P08LogValue_exact q11EdgeS002G008082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P08U = N3.frac (5749643471762139610351) (5023108504669233245000) := rfl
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
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (5749643471762139610351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5749643471762139610351 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P08LogValue.lo = N3.frac (317033719315) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G008082P08LogValue.hi = N3.frac (158516861497) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317033719315 : Int) * (2199023255552 : Int) = (317033719315 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.lo) = N3.frac (317033719315) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158516861497 : Int) * (1099511627776 : Int) = (158516861497 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.hi) = N3.frac (158516861497) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P08AtanValue.lo = N3.frac (1579152748121) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082P08AtanValue.hi = N3.frac (1579152748123) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317033719315 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881989536237 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1881989536237) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5749643471762139610351 : Int) * (-1881989536237 : Int) * (11045932416928675883351529226240000 : Int) = (-10820768850949723730459326374789187 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.lo) - (1 : Rat))) = N3.frac (-10820768850949723730459326374789187) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1579152748121 : Int) * (8629634700725528033868382208 : Int) = (1920660358070926068745078125 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P08AtanValue.lo) = N3.frac (1920660358070926068745078125) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10820768850949723730459326374789187 : Int) * 8629634700725528033868382208 + (1920660358070926068745078125 : Int) * 11045932416928675883351529226240000) * (11045932416928675883351529226240000 : Int) = (-8362323592618938362465626374789187 : Int) * 11045932416928675883351529226240000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P08AtanValue.lo)) = N3.frac (-8362323592618938362465626374789187) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158516861497 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940994766279 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940994766279) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5749643471762139610351 : Int) * (-940994766279 : Int) * (5522966208464337941675764613120000 : Int) = (-5410384414898392698923207374153929 : Int) * 5023108504669233245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.hi) - (1 : Rat))) = N3.frac (-5410384414898392698923207374153929) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1579152748123 : Int) * (8629634700725528033868382208 : Int) = (1920660358073358588791484375 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P08AtanValue.hi) = N3.frac (1920660358073358588791484375) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5410384414898392698923207374153929 : Int) * 8629634700725528033868382208 + (1920660358073358588791484375 : Int) * 5522966208464337941675764613120000) * (5522966208464337941675764613120000 : Int) = (-4181161785731443202096657374153929 : Int) * 5522966208464337941675764613120000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P08AtanValue.hi)) = N3.frac (-4181161785731443202096657374153929) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11045932416928675883351529226240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-832385323237 : Int) * 11045932416928675883351529226240000 ≤ (-8362323592618938362465626374789187 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9135308138376405690138054925221888 rfl
  have hInt80 : (-8362323592618938362465626374789187 : Int) * 1099511627776 < ((-832385323237 : Int)+1) * 11045932416928675883351529226240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1910624278552270193213474301018111 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P08AtanValue.lo))) = N3.frac (-832385323237) 1099511627776 := root129_rdn_cert (-832385323237 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5522966208464337941675764613120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-832385321130 : Int)-1) * 5522966208464337941675764613120000 < (-4181161785731443202096657374153929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3863382020103390227316830262788095 rfl
  have hInt84 : (-4181161785731443202096657374153929 : Int) * 1099511627776 ≤ (-832385321130 : Int) * 5522966208464337941675764613120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1659584188360947714358934350331904 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P08AtanValue.hi))) = N3.frac (-832385321130) 1099511627776 := root129_rup_cert (-832385321130 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P08.g.lo = N3.frac (-832385323237) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-832385323237 : Int) * 1099511627776 = (-832385323237 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P08AtanValue.lo))) = q11EdgeS002G008082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P08.g.hi = N3.frac (-416192660565) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-832385321130 : Int) * 549755813888 = (-416192660565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P08AtanValue.hi))) = q11EdgeS002G008082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P08.l.lo = N3.frac (317033719315) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317033719315 : Int) * 2199023255552 = (317033719315 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.lo) = q11EdgeS002G008082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P08.l.hi = N3.frac (158516861497) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158516861497 : Int) * 1099511627776 = (158516861497 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P08LogValue.hi) = q11EdgeS002G008082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P08.a.lo = N3.frac (1579152748121) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1579152748121 : Int) * 1099511627776 = (1579152748121 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082P08AtanValue.lo = q11EdgeS002G008082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P08.a.hi = N3.frac (1579152748123) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1579152748123 : Int) * 1099511627776 = (1579152748123 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082P08AtanValue.hi = q11EdgeS002G008082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P08_exact : edge (q11EdgeS002G008082X - pinnedEdge 8) q11EdgeS002G008082Y = q11EdgeS002G008082P08 := by
  rw [q11EdgeS002G008082P08U_exact]
  exact q11EdgeS002G008082P08AtU_exact

end Li2Lean.P0.Q11Data
end
