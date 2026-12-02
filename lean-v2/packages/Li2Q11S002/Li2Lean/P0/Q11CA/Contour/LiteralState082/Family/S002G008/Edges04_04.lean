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
def q11EdgeS002G008082P04U : Rat := ((8261197724096756232851 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082P04LogArgument : Rat := ((68853304383301055217754852230843516931588201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082P04AtanArgument : Rat := ((8261197724096756232851 : Rat) / 778406414850000000000)
theorem q11EdgeS002G008082P04U_exact : q11EdgeS002G008082X - pinnedEdge 4 = q11EdgeS002G008082P04U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (24 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (8261197724096756232851 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 4) = N3.frac (8261197724096756232851) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P04U = N3.frac (8261197724096756232851) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8261197724096756232851 : Int) * 5023108504669233245000 = (8261197724096756232851 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 4) = q11EdgeS002G008082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P04LogArgument_exact : q11EdgeS002G008082P04U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P04LogArgument := by
  have hBridge1 : q11EdgeS002G008082P04U = N3.frac (8261197724096756232851) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8261197724096756232851 : Int) * (8261197724096756232851 : Int) * (25231619049680380424685904096213230025000000 : Int) = (68247387836621424917232352230843516931588201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082P04U * q11EdgeS002G008082P04U) = N3.frac (68247387836621424917232352230843516931588201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04U ^ 2) = (q11EdgeS002G008082P04U * q11EdgeS002G008082P04U) := pow_two q11EdgeS002G008082P04U
  have hBridge8 : (q11EdgeS002G008082P04U ^ 2) = N3.frac (68247387836621424917232352230843516931588201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((68247387836621424917232352230843516931588201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (68853304383301055217754852230843516931588201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P04U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (68853304383301055217754852230843516931588201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P04LogArgument = N3.frac (68853304383301055217754852230843516931588201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68853304383301055217754852230843516931588201 : Int) * 25231619049680380424685904096213230025000000 = (68853304383301055217754852230843516931588201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082P04U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P04AtanArgument_exact : q11EdgeS002G008082P04U / q11EdgeS002G008082Y = q11EdgeS002G008082P04AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P04U = N3.frac (8261197724096756232851) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8261197724096756232851 : Int) * 1004621700933846649 * (778406414850000000000 : Int) = (8261197724096756232851 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P04U / q11EdgeS002G008082Y) = N3.frac (8261197724096756232851) (778406414850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P04AtanArgument = N3.frac (8261197724096756232851) (778406414850000000000) := rfl
  have hInt10 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8261197724096756232851 : Int) * 778406414850000000000 = (8261197724096756232851 : Int) * 778406414850000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P04U / q11EdgeS002G008082Y) = q11EdgeS002G008082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P04LogK : Int := 2
def q11EdgeS002G008082P04LogDown : Rat := ((750100584421 : Rat) / 1099511627776)
def q11EdgeS002G008082P04LogUp : Rat := ((375050292211 : Rat) / 549755813888)
def q11EdgeS002G008082P04LogY : Rat := ((-349411043355 : Rat) / 1849612212197)
theorem q11EdgeS002G008082P04LogK_exact : logRed q11EdgeS002G008082P04LogArgument = q11EdgeS002G008082P04LogK := by
  have hBridge1 : q11EdgeS002G008082P04LogArgument = N3.frac (68853304383301055217754852230843516931588201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3308394458453407089565755295879177679651801 : Int) * 68853304383301055217754852230843516931588201 + (-9028112314925127906105338024627896039510864 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P04LogArgument.num = (68853304383301055217754852230843516931588201 : Int) ∧ q11EdgeS002G008082P04LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (3308394458453407089565755295879177679651801) (-9028112314925127906105338024627896039510864) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 68853304383301055217754852230843516931588201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (68853304383301055217754852230843516931588201 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 68853304383301055217754852230843516931588201 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (68853304383301055217754852230843516931588201 : Int) * 1 * (50463238099360760849371808192426460050000000 : Int) = (68853304383301055217754852230843516931588201 : Int) * 25231619049680380424685904096213230025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P04LogArgument / pow2z (1 : Int)) = N3.frac (68853304383301055217754852230843516931588201) (50463238099360760849371808192426460050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50463238099360760849371808192426460050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50463238099360760849371808192426460049999999 rfl
  have hInt41 : (4 : Int) * 50463238099360760849371808192426460050000000 < (68853304383301055217754852230843516931588201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4706960752460122255777323922824710594764602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G008082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 68853304383301055217754852230843516931588201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G008082P04LogArgument (1) he hBridge42
theorem q11EdgeS002G008082P04LogDown_exact : rdn (q11EdgeS002G008082P04LogArgument / pow2z q11EdgeS002G008082P04LogK) = q11EdgeS002G008082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogArgument = N3.frac (68853304383301055217754852230843516931588201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68853304383301055217754852230843516931588201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (68853304383301055217754852230843516931588201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P04LogArgument / pow2z q11EdgeS002G008082P04LogK) = N3.frac (68853304383301055217754852230843516931588201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100926476198721521698743616384852920100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (750100584421 : Int) * 100926476198721521698743616384852920100000000 ≤ (68853304383301055217754852230843516931588201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26579095474076360735893595848741952325470976 rfl
  have hInt18 : (68853304383301055217754852230843516931588201 : Int) * 1099511627776 < ((750100584421 : Int)+1) * 100926476198721521698743616384852920100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74347380724645160962850020536110967774529023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P04LogArgument / pow2z q11EdgeS002G008082P04LogK)) = N3.frac (750100584421) 1099511627776 := root129_rdn_cert (750100584421 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P04LogDown = N3.frac (750100584421) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750100584421 : Int) * 1099511627776 = (750100584421 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P04LogArgument / pow2z q11EdgeS002G008082P04LogK)) = q11EdgeS002G008082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P04LogUp_exact : rup (q11EdgeS002G008082P04LogArgument / pow2z q11EdgeS002G008082P04LogK) = q11EdgeS002G008082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P04LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogArgument = N3.frac (68853304383301055217754852230843516931588201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68853304383301055217754852230843516931588201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (68853304383301055217754852230843516931588201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P04LogArgument / pow2z q11EdgeS002G008082P04LogK) = N3.frac (68853304383301055217754852230843516931588201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100926476198721521698743616384852920100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((750100584422 : Int)-1) * 100926476198721521698743616384852920100000000 < (68853304383301055217754852230843516931588201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26579095474076360735893595848741952325470975 rfl
  have hInt18 : (68853304383301055217754852230843516931588201 : Int) * 1099511627776 ≤ (750100584422 : Int) * 100926476198721521698743616384852920100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74347380724645160962850020536110967774529024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P04LogArgument / pow2z q11EdgeS002G008082P04LogK)) = N3.frac (750100584422) 1099511627776 := root129_rup_cert (750100584422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P04LogUp = N3.frac (375050292211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (750100584422 : Int) * 549755813888 = (375050292211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P04LogArgument / pow2z q11EdgeS002G008082P04LogK)) = q11EdgeS002G008082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P04LogY_exact : logCoordinate q11EdgeS002G008082P04LogDown = q11EdgeS002G008082P04LogY := by
  have hBridge1 : q11EdgeS002G008082P04LogDown = N3.frac (750100584421) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((750100584421 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-349411043355 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P04LogDown - (1 : Rat)) = N3.frac (-349411043355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((750100584421 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1849612212197 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P04LogDown + (1 : Rat)) = N3.frac (1849612212197) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-349411043355 : Int) * 1099511627776 * (1849612212197 : Int) = (-349411043355 : Int) * 1099511627776 * (1849612212197 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P04LogDown - (1 : Rat)) / (q11EdgeS002G008082P04LogDown + (1 : Rat))) = N3.frac (-349411043355) (1849612212197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P04LogDown = ((q11EdgeS002G008082P04LogDown - (1 : Rat)) / (q11EdgeS002G008082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P04LogDown = N3.frac (-349411043355) (1849612212197) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt23 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-349411043355 : Int) * 1849612212197 = (-349411043355 : Int) * 1849612212197 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P04LogDown = q11EdgeS002G008082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P04LogH0 : Rat := ((3320112596414339810392834330170292542231650503717615069548624283786205931520482477586418666135666521560432886808417828294068 : Rat) / 3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343)
def q11EdgeS002G008082P04LogH1 : Rat := ((979903329706467504705590840636286725679745065857396233742660552230722566350654111589756859901386247 : Rat) / 2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581)
def q11EdgeS002G008082P04LogH2 : Rat := ((287622068859648149748101307321359414892006162386867906804882224840500394528 : Rat) / 1401367849574280749807498963770184569840148611461051564118556611693032459515)
def q11EdgeS002G008082P04LogH3 : Rat := ((12038028793990563581230386665062806377228856217781 : Rat) / 81925816208714670266300686666325346906504437097367)
def q11EdgeS002G008082P04LogH4 : Rat := ((3520955580505177174376284 : Rat) / 30789588019574521400101281)
def q11EdgeS002G008082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P04LogP1 : Rat := ((122088077218429689656025 : Rat) / 3421065335508280155566809)
def q11EdgeS002G008082P04LogP2 : Rat := ((14905498598893250587333296751077394882818800625 : Rat) / 11703688029816381466614383809475049558072062442481)
def q11EdgeS002G008082P04LogP3 : Rat := ((1819783663920874725611210946738610884650859488062498166872959305015625 : Rat) / 40039081416408021423071398964862416281147103184601473260530188905515213129)
def q11EdgeS002G008082P04LogP4 : Rat := ((222173888481608656359116159175575408436897252455254174172815487657945074630177236963500390625 : Rat) / 136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361)
def q11EdgeS002G008082P04LogP5 : Rat := ((27124782852861424232148399512748840736134972582921810969553284286453786768449386351401903349233794679577609384765625 : Rat) / 468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049)
def q11EdgeS002G008082P04LogP6 : Rat := ((3311612583473283132521789001312897488766617822552198309864349297675053372847910732198264571797384559602091306874280275900863003281494140625 : Rat) / 1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641)
theorem q11EdgeS002G008082P04LogH6_exact : hsum (q11EdgeS002G008082P04LogY ^ 2) 6 0 = q11EdgeS002G008082P04LogH6 := by
  have hBridge1 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt2 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge6 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge8 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P04LogH5_exact : hsum (q11EdgeS002G008082P04LogY ^ 2) 5 1 = q11EdgeS002G008082P04LogH5 := by
  have hBridge1 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt2 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge6 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge8 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122088077218429689656025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3421065335508280155566809 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH6)) = q11EdgeS002G008082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 5 0 q11EdgeS002G008082P04LogH6 q11EdgeS002G008082P04LogH5 q11EdgeS002G008082P04LogH6_exact hBridge32
theorem q11EdgeS002G008082P04LogH4_exact : hsum (q11EdgeS002G008082P04LogY ^ 2) 4 2 = q11EdgeS002G008082P04LogH4 := by
  have hBridge1 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt2 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge6 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge8 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogH4 = N3.frac (3520955580505177174376284) (30789588019574521400101281) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122088077218429689656025 : Int) * (1 : Int) * (3421065335508280155566809 : Int) = (11098916110766335423275 : Int) * 3421065335508280155566809 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH5) = N3.frac (11098916110766335423275) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30789588019574521400101281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3421065335508280155566809 + (11098916110766335423275 : Int) * 9) * (30789588019574521400101281 : Int) = (3520955580505177174376284 : Int) * 9 * 3421065335508280155566809 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH5)) = N3.frac (3520955580505177174376284) (30789588019574521400101281) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30789588019574521400101281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30789588019574521400101281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3520955580505177174376284 : Int) * 30789588019574521400101281 = (3520955580505177174376284 : Int) * 30789588019574521400101281 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH5)) = q11EdgeS002G008082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 4 1 q11EdgeS002G008082P04LogH5 q11EdgeS002G008082P04LogH4 q11EdgeS002G008082P04LogH5_exact hBridge32
theorem q11EdgeS002G008082P04LogH3_exact : hsum (q11EdgeS002G008082P04LogY ^ 2) 3 3 = q11EdgeS002G008082P04LogH3 := by
  have hBridge1 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt2 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge6 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge8 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogH3 = N3.frac (12038028793990563581230386665062806377228856217781) (81925816208714670266300686666325346906504437097367) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P04LogH4 = N3.frac (3520955580505177174376284) (30789588019574521400101281) := rfl
  have hInt19 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30789588019574521400101281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11703688029816381466614383809475049558072062442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122088077218429689656025 : Int) * (3520955580505177174376284 : Int) * (11703688029816381466614383809475049558072062442481 : Int) = (47762966310597444945143265083965259879541967900 : Int) * 3421065335508280155566809 * 30789588019574521400101281 := rfl
  have hBridge23 : ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH4) = N3.frac (47762966310597444945143265083965259879541967900) (11703688029816381466614383809475049558072062442481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11703688029816381466614383809475049558072062442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (81925816208714670266300686666325346906504437097367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11703688029816381466614383809475049558072062442481 + (47762966310597444945143265083965259879541967900 : Int) * 7) * (81925816208714670266300686666325346906504437097367 : Int) = (12038028793990563581230386665062806377228856217781 : Int) * 7 * 11703688029816381466614383809475049558072062442481 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH4)) = N3.frac (12038028793990563581230386665062806377228856217781) (81925816208714670266300686666325346906504437097367) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81925816208714670266300686666325346906504437097367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (81925816208714670266300686666325346906504437097367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12038028793990563581230386665062806377228856217781 : Int) * 81925816208714670266300686666325346906504437097367 = (12038028793990563581230386665062806377228856217781 : Int) * 81925816208714670266300686666325346906504437097367 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH4)) = q11EdgeS002G008082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 3 2 q11EdgeS002G008082P04LogH4 q11EdgeS002G008082P04LogH3 q11EdgeS002G008082P04LogH4_exact hBridge32
theorem q11EdgeS002G008082P04LogH2_exact : hsum (q11EdgeS002G008082P04LogY ^ 2) 2 4 = q11EdgeS002G008082P04LogH2 := by
  have hBridge1 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt2 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge6 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge8 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogH2 = N3.frac (287622068859648149748101307321359414892006162386867906804882224840500394528) (1401367849574280749807498963770184569840148611461051564118556611693032459515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P04LogH3 = N3.frac (12038028793990563581230386665062806377228856217781) (81925816208714670266300686666325346906504437097367) := rfl
  have hInt19 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (81925816208714670266300686666325346906504437097367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (280273569914856149961499792754036913968029722292210312823711322338606491903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122088077218429689656025 : Int) * (12038028793990563581230386665062806377228856217781 : Int) * (280273569914856149961499792754036913968029722292210312823711322338606491903 : Int) = (1469699788958399957320302913464500184795288018931518796234180500378780525 : Int) * 3421065335508280155566809 * 81925816208714670266300686666325346906504437097367 := rfl
  have hBridge23 : ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH3) = N3.frac (1469699788958399957320302913464500184795288018931518796234180500378780525) (280273569914856149961499792754036913968029722292210312823711322338606491903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (280273569914856149961499792754036913968029722292210312823711322338606491903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1401367849574280749807498963770184569840148611461051564118556611693032459515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 280273569914856149961499792754036913968029722292210312823711322338606491903 + (1469699788958399957320302913464500184795288018931518796234180500378780525 : Int) * 5) * (1401367849574280749807498963770184569840148611461051564118556611693032459515 : Int) = (287622068859648149748101307321359414892006162386867906804882224840500394528 : Int) * 5 * 280273569914856149961499792754036913968029722292210312823711322338606491903 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH3)) = N3.frac (287622068859648149748101307321359414892006162386867906804882224840500394528) (1401367849574280749807498963770184569840148611461051564118556611693032459515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1401367849574280749807498963770184569840148611461051564118556611693032459515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1401367849574280749807498963770184569840148611461051564118556611693032459515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (287622068859648149748101307321359414892006162386867906804882224840500394528 : Int) * 1401367849574280749807498963770184569840148611461051564118556611693032459515 = (287622068859648149748101307321359414892006162386867906804882224840500394528 : Int) * 1401367849574280749807498963770184569840148611461051564118556611693032459515 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH3)) = q11EdgeS002G008082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 2 3 q11EdgeS002G008082P04LogH3 q11EdgeS002G008082P04LogH2 q11EdgeS002G008082P04LogH3_exact hBridge32
theorem q11EdgeS002G008082P04LogH1_exact : hsum (q11EdgeS002G008082P04LogY ^ 2) 1 5 = q11EdgeS002G008082P04LogH1 := by
  have hBridge1 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt2 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge6 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge8 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogH1 = N3.frac (979903329706467504705590840636286725679745065857396233742660552230722566350654111589756859901386247) (2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P04LogH2 = N3.frac (287622068859648149748101307321359414892006162386867906804882224840500394528) (1401367849574280749807498963770184569840148611461051564118556611693032459515) := rfl
  have hInt19 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1401367849574280749807498963770184569840148611461051564118556611693032459515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (958834194494870769862436528195523925883421276722072163191301342856977715450128343596886292034047527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122088077218429689656025 : Int) * (287622068859648149748101307321359414892006162386867906804882224840500394528 : Int) * (958834194494870769862436528195523925883421276722072163191301342856977715450128343596886292034047527 : Int) = (7023045070532244947718104146920933265441263045108023517119736457914950300175255997623522622446240 : Int) * 3421065335508280155566809 * 1401367849574280749807498963770184569840148611461051564118556611693032459515 := rfl
  have hBridge23 : ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH2) = N3.frac (7023045070532244947718104146920933265441263045108023517119736457914950300175255997623522622446240) (958834194494870769862436528195523925883421276722072163191301342856977715450128343596886292034047527) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (958834194494870769862436528195523925883421276722072163191301342856977715450128343596886292034047527 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 958834194494870769862436528195523925883421276722072163191301342856977715450128343596886292034047527 + (7023045070532244947718104146920933265441263045108023517119736457914950300175255997623522622446240 : Int) * 3) * (2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581 : Int) = (979903329706467504705590840636286725679745065857396233742660552230722566350654111589756859901386247 : Int) * 3 * 958834194494870769862436528195523925883421276722072163191301342856977715450128343596886292034047527 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH2)) = N3.frac (979903329706467504705590840636286725679745065857396233742660552230722566350654111589756859901386247) (2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (979903329706467504705590840636286725679745065857396233742660552230722566350654111589756859901386247 : Int) * 2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581 = (979903329706467504705590840636286725679745065857396233742660552230722566350654111589756859901386247 : Int) * 2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH2)) = q11EdgeS002G008082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 1 4 q11EdgeS002G008082P04LogH2 q11EdgeS002G008082P04LogH1 q11EdgeS002G008082P04LogH2_exact hBridge32
theorem q11EdgeS002G008082P04LogH0_exact : hsum (q11EdgeS002G008082P04LogY ^ 2) 0 6 = q11EdgeS002G008082P04LogH0 := by
  have hBridge1 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt2 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge6 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge8 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P04LogH0 = N3.frac (3320112596414339810392834330170292542231650503717615069548624283786205931520482477586418666135666521560432886808417828294068) (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P04LogH1 = N3.frac (979903329706467504705590840636286725679745065857396233742660552230722566350654111589756859901386247) (2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581) := rfl
  have hInt19 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (122088077218429689656025 : Int) * (979903329706467504705590840636286725679745065857396233742660552230722566350654111589756859901386247 : Int) * (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 : Int) = (39878171127933190771061092364743763804928165258080963317751424733628664381203381122183947351409468860007877205964698562725 : Int) * 3421065335508280155566809 * 2876502583484612309587309584586571777650263830166216489573904028570933146350385030790658876102142581 := rfl
  have hBridge23 : ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH1) = N3.frac (39878171127933190771061092364743763804928165258080963317751424733628664381203381122183947351409468860007877205964698562725) (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 + (39878171127933190771061092364743763804928165258080963317751424733628664381203381122183947351409468860007877205964698562725 : Int) * 1) * (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 : Int) = (3320112596414339810392834330170292542231650503717615069548624283786205931520482477586418666135666521560432886808417828294068 : Int) * 1 * 3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH1)) = N3.frac (3320112596414339810392834330170292542231650503717615069548624283786205931520482477586418666135666521560432886808417828294068) (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3320112596414339810392834330170292542231650503717615069548624283786205931520482477586418666135666521560432886808417828294068 : Int) * 3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 = (3320112596414339810392834330170292542231650503717615069548624283786205931520482477586418666135666521560432886808417828294068 : Int) * 3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P04LogY ^ 2) * q11EdgeS002G008082P04LogH1)) = q11EdgeS002G008082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 0 5 q11EdgeS002G008082P04LogH1 q11EdgeS002G008082P04LogH0 q11EdgeS002G008082P04LogH1_exact hBridge32
theorem q11EdgeS002G008082P04LogP0_exact : (q11EdgeS002G008082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P04LogP0 := by
  have hBridge1 : q11EdgeS002G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P04LogP1_exact : (q11EdgeS002G008082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P04LogP1 := by
  have hBridge1 : q11EdgeS002G008082P04LogP1 = N3.frac (122088077218429689656025) (3421065335508280155566809) := rfl
  have hBridge2 : q11EdgeS002G008082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt4 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge8 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge10 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (122088077218429689656025 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1 * 3421065335508280155566809 := rfl
  have hBridge15 : (q11EdgeS002G008082P04LogP0 * (q11EdgeS002G008082P04LogY ^ 2)) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (122088077218429689656025 : Int) * 3421065335508280155566809 = (122088077218429689656025 : Int) * 3421065335508280155566809 := rfl
  have hBridge19 : (q11EdgeS002G008082P04LogP0 * (q11EdgeS002G008082P04LogY ^ 2)) = q11EdgeS002G008082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 0 q11EdgeS002G008082P04LogP0 q11EdgeS002G008082P04LogP1 q11EdgeS002G008082P04LogP0_exact hBridge19
theorem q11EdgeS002G008082P04LogP2_exact : (q11EdgeS002G008082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P04LogP2 := by
  have hBridge1 : q11EdgeS002G008082P04LogP2 = N3.frac (14905498598893250587333296751077394882818800625) (11703688029816381466614383809475049558072062442481) := rfl
  have hBridge2 : q11EdgeS002G008082P04LogP1 = N3.frac (122088077218429689656025) (3421065335508280155566809) := rfl
  have hBridge3 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt4 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge8 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge10 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge9.trans hBridge8
  have hInt11 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11703688029816381466614383809475049558072062442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (122088077218429689656025 : Int) * (122088077218429689656025 : Int) * (11703688029816381466614383809475049558072062442481 : Int) = (14905498598893250587333296751077394882818800625 : Int) * 3421065335508280155566809 * 3421065335508280155566809 := rfl
  have hBridge15 : (q11EdgeS002G008082P04LogP1 * (q11EdgeS002G008082P04LogY ^ 2)) = N3.frac (14905498598893250587333296751077394882818800625) (11703688029816381466614383809475049558072062442481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11703688029816381466614383809475049558072062442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11703688029816381466614383809475049558072062442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14905498598893250587333296751077394882818800625 : Int) * 11703688029816381466614383809475049558072062442481 = (14905498598893250587333296751077394882818800625 : Int) * 11703688029816381466614383809475049558072062442481 := rfl
  have hBridge19 : (q11EdgeS002G008082P04LogP1 * (q11EdgeS002G008082P04LogY ^ 2)) = q11EdgeS002G008082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 1 q11EdgeS002G008082P04LogP1 q11EdgeS002G008082P04LogP2 q11EdgeS002G008082P04LogP1_exact hBridge19
theorem q11EdgeS002G008082P04LogP3_exact : (q11EdgeS002G008082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P04LogP3 := by
  have hBridge1 : q11EdgeS002G008082P04LogP3 = N3.frac (1819783663920874725611210946738610884650859488062498166872959305015625) (40039081416408021423071398964862416281147103184601473260530188905515213129) := rfl
  have hBridge2 : q11EdgeS002G008082P04LogP2 = N3.frac (14905498598893250587333296751077394882818800625) (11703688029816381466614383809475049558072062442481) := rfl
  have hBridge3 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt4 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge8 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge10 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge9.trans hBridge8
  have hInt11 : (11703688029816381466614383809475049558072062442481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (40039081416408021423071398964862416281147103184601473260530188905515213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14905498598893250587333296751077394882818800625 : Int) * (122088077218429689656025 : Int) * (40039081416408021423071398964862416281147103184601473260530188905515213129 : Int) = (1819783663920874725611210946738610884650859488062498166872959305015625 : Int) * 11703688029816381466614383809475049558072062442481 * 3421065335508280155566809 := rfl
  have hBridge15 : (q11EdgeS002G008082P04LogP2 * (q11EdgeS002G008082P04LogY ^ 2)) = N3.frac (1819783663920874725611210946738610884650859488062498166872959305015625) (40039081416408021423071398964862416281147103184601473260530188905515213129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40039081416408021423071398964862416281147103184601473260530188905515213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (40039081416408021423071398964862416281147103184601473260530188905515213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1819783663920874725611210946738610884650859488062498166872959305015625 : Int) * 40039081416408021423071398964862416281147103184601473260530188905515213129 = (1819783663920874725611210946738610884650859488062498166872959305015625 : Int) * 40039081416408021423071398964862416281147103184601473260530188905515213129 := rfl
  have hBridge19 : (q11EdgeS002G008082P04LogP2 * (q11EdgeS002G008082P04LogY ^ 2)) = q11EdgeS002G008082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 2 q11EdgeS002G008082P04LogP2 q11EdgeS002G008082P04LogP3 q11EdgeS002G008082P04LogP2_exact hBridge19
theorem q11EdgeS002G008082P04LogP4_exact : (q11EdgeS002G008082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P04LogP4 := by
  have hBridge1 : q11EdgeS002G008082P04LogP4 = N3.frac (222173888481608656359116159175575408436897252455254174172815487657945074630177236963500390625) (136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361) := rfl
  have hBridge2 : q11EdgeS002G008082P04LogP3 = N3.frac (1819783663920874725611210946738610884650859488062498166872959305015625) (40039081416408021423071398964862416281147103184601473260530188905515213129) := rfl
  have hBridge3 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt4 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge8 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge10 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge9.trans hBridge8
  have hInt11 : (40039081416408021423071398964862416281147103184601473260530188905515213129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1819783663920874725611210946738610884650859488062498166872959305015625 : Int) * (122088077218429689656025 : Int) * (136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361 : Int) = (222173888481608656359116159175575408436897252455254174172815487657945074630177236963500390625 : Int) * 40039081416408021423071398964862416281147103184601473260530188905515213129 * 3421065335508280155566809 := rfl
  have hBridge15 : (q11EdgeS002G008082P04LogP3 * (q11EdgeS002G008082P04LogY ^ 2)) = N3.frac (222173888481608656359116159175575408436897252455254174172815487657945074630177236963500390625) (136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222173888481608656359116159175575408436897252455254174172815487657945074630177236963500390625 : Int) * 136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361 = (222173888481608656359116159175575408436897252455254174172815487657945074630177236963500390625 : Int) * 136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361 := rfl
  have hBridge19 : (q11EdgeS002G008082P04LogP3 * (q11EdgeS002G008082P04LogY ^ 2)) = q11EdgeS002G008082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 3 q11EdgeS002G008082P04LogP3 q11EdgeS002G008082P04LogP4 q11EdgeS002G008082P04LogP3_exact hBridge19
theorem q11EdgeS002G008082P04LogP5_exact : (q11EdgeS002G008082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P04LogP5 := by
  have hBridge1 : q11EdgeS002G008082P04LogP5 = N3.frac (27124782852861424232148399512748840736134972582921810969553284286453786768449386351401903349233794679577609384765625) (468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049) := rfl
  have hBridge2 : q11EdgeS002G008082P04LogP4 = N3.frac (222173888481608656359116159175575408436897252455254174172815487657945074630177236963500390625) (136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361) := rfl
  have hBridge3 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt4 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge8 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge10 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge9.trans hBridge8
  have hInt11 : (136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (222173888481608656359116159175575408436897252455254174172815487657945074630177236963500390625 : Int) * (122088077218429689656025 : Int) * (468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049 : Int) = (27124782852861424232148399512748840736134972582921810969553284286453786768449386351401903349233794679577609384765625 : Int) * 136976313499267252837490932599360560840488753817438880455900191836711102207161191942412327433435361 * 3421065335508280155566809 := rfl
  have hBridge15 : (q11EdgeS002G008082P04LogP4 * (q11EdgeS002G008082P04LogY ^ 2)) = N3.frac (27124782852861424232148399512748840736134972582921810969553284286453786768449386351401903349233794679577609384765625) (468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27124782852861424232148399512748840736134972582921810969553284286453786768449386351401903349233794679577609384765625 : Int) * 468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049 = (27124782852861424232148399512748840736134972582921810969553284286453786768449386351401903349233794679577609384765625 : Int) * 468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049 := rfl
  have hBridge19 : (q11EdgeS002G008082P04LogP4 * (q11EdgeS002G008082P04LogY ^ 2)) = q11EdgeS002G008082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 4 q11EdgeS002G008082P04LogP4 q11EdgeS002G008082P04LogP5 q11EdgeS002G008082P04LogP4_exact hBridge19
theorem q11EdgeS002G008082P04LogP6_exact : (q11EdgeS002G008082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P04LogP6 := by
  have hBridge1 : q11EdgeS002G008082P04LogP6 = N3.frac (3311612583473283132521789001312897488766617822552198309864349297675053372847910732198264571797384559602091306874280275900863003281494140625) (1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641) := rfl
  have hBridge2 : q11EdgeS002G008082P04LogP5 = N3.frac (27124782852861424232148399512748840736134972582921810969553284286453786768449386351401903349233794679577609384765625) (468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049) := rfl
  have hBridge3 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hInt4 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge8 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge10 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge9.trans hBridge8
  have hInt11 : (468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27124782852861424232148399512748840736134972582921810969553284286453786768449386351401903349233794679577609384765625 : Int) * (122088077218429689656025 : Int) * (1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641 : Int) = (3311612583473283132521789001312897488766617822552198309864349297675053372847910732198264571797384559602091306874280275900863003281494140625 : Int) * 468604917898058088517396176829364111203817476922790586604410408436082466734182728066319245540608150385775001371779018533049 * 3421065335508280155566809 := rfl
  have hBridge15 : (q11EdgeS002G008082P04LogP5 * (q11EdgeS002G008082P04LogY ^ 2)) = N3.frac (3311612583473283132521789001312897488766617822552198309864349297675053372847910732198264571797384559602091306874280275900863003281494140625) (1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3311612583473283132521789001312897488766617822552198309864349297675053372847910732198264571797384559602091306874280275900863003281494140625 : Int) * 1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641 = (3311612583473283132521789001312897488766617822552198309864349297675053372847910732198264571797384559602091306874280275900863003281494140625 : Int) * 1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641 := rfl
  have hBridge19 : (q11EdgeS002G008082P04LogP5 * (q11EdgeS002G008082P04LogY ^ 2)) = q11EdgeS002G008082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04LogY ^ 2) 5 q11EdgeS002G008082P04LogP5 q11EdgeS002G008082P04LogP6 q11EdgeS002G008082P04LogP5_exact hBridge19
def q11EdgeS002G008082P04LogPositive : QI := ⟨((1103778046275 : Rat) / 1099511627776), ((1103778048057 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082P04LogPositive_exact : logPos q11EdgeS002G008082P04LogArgument q11EdgeS002G008082P04LogK = q11EdgeS002G008082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P04LogArgument q11EdgeS002G008082P04LogK q11EdgeS002G008082P04LogDown q11EdgeS002G008082P04LogUp q11EdgeS002G008082P04LogY q11EdgeS002G008082P04LogH0 q11EdgeS002G008082P04LogP6 q11EdgeS002G008082P04LogPositive
    q11EdgeS002G008082P04LogDown_exact q11EdgeS002G008082P04LogUp_exact q11EdgeS002G008082P04LogY_exact q11EdgeS002G008082P04LogH0_exact q11EdgeS002G008082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P04LogDown = N3.frac (750100584421) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P04LogUp = N3.frac (375050292211) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082P04LogY = N3.frac (-349411043355) (1849612212197) := rfl
  have hBridge7 : q11EdgeS002G008082P04LogH0 = N3.frac (3320112596414339810392834330170292542231650503717615069548624283786205931520482477586418666135666521560432886808417828294068) (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343) := rfl
  have hBridge8 : q11EdgeS002G008082P04LogP6 = N3.frac (3311612583473283132521789001312897488766617822552198309864349297675053372847910732198264571797384559602091306874280275900863003281494140625) (1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (750100584421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750100584420 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1849612212197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1849612212196 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-349411043355 : Int) * 1 < (0 : Int) * 1849612212197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 349411043354 rfl
  have hBridge16 : q11EdgeS002G008082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082P04LogY) = N3.frac (349411043355) (1849612212197) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-349411043355) (1849612212197))
  have hInt18 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-349411043355 : Int) * (3320112596414339810392834330170292542231650503717615069548624283786205931520482477586418666135666521560432886808417828294068 : Int) * (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 : Int) = (-1160084006369212505032873115720464472006736402607683187743255699902627824289461464046465948312310645276774457665183889381013539637318140 : Int) * 1849612212197 * 3280234425286406619621773237805548778426722338459534106230872859052577267139279096464234718784257052700425009602453129731343 := rfl
  have hBridge22 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0) = N3.frac (-1160084006369212505032873115720464472006736402607683187743255699902627824289461464046465948312310645276774457665183889381013539637318140) (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1160084006369212505032873115720464472006736402607683187743255699902627824289461464046465948312310645276774457665183889381013539637318140 : Int) * (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 : Int) = (-2320168012738425010065746231440928944013472805215366375486511399805255648578922928092931896624621290553548915330367778762027079274636280 : Int) * 1 * 6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) = N3.frac (-2320168012738425010065746231440928944013472805215366375486511399805255648578922928092931896624621290553548915330367778762027079274636280) (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2965165201738218799304495760433026205495356748361121296556294469426644807667902421792983668263638447205607024157515913770831269777811190680151693259046980108277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (349411043355 : Int) * (3311612583473283132521789001312897488766617822552198309864349297675053372847910732198264571797384559602091306874280275900863003281494140625 : Int) * (2965165201738218799304495760433026205495356748361121296556294469426644807667902421792983668263638447205607024157515913770831269777811190680151693259046980108277 : Int) = (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875 : Int) * 1849612212197 * 1603128040669750171011822329351974026982158498554309973566013309082833945831767753523096559669334852418647449020542240188120280674677712058293970641 := rfl
  have hBridge32 : ((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) = N3.frac (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875) (2965165201738218799304495760433026205495356748361121296556294469426644807667902421792983668263638447205607024157515913770831269777811190680151693259046980108277) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1849612212197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-349411043355 : Int) * (-349411043355 : Int) * (3421065335508280155566809 : Int) = (122088077218429689656025 : Int) * 1849612212197 * 1849612212197 := rfl
  have hBridge37 : (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) = N3.frac (122088077218429689656025) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082P04LogY ^ 2) = (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogY) := pow_two q11EdgeS002G008082P04LogY
  have hBridge39 : (q11EdgeS002G008082P04LogY ^ 2) = N3.frac (122088077218429689656025) (3421065335508280155566809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3421065335508280155566809 - (122088077218429689656025 : Int) * 1) * (3421065335508280155566809 : Int) = (3298977258289850465910784 : Int) * 1 * 3421065335508280155566809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2)) = N3.frac (3298977258289850465910784) (3421065335508280155566809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2965165201738218799304495760433026205495356748361121296556294469426644807667902421792983668263638447205607024157515913770831269777811190680151693259046980108277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3421065335508280155566809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2859346901702323412523524346895141422486110189597699451730641523217945192834651611955750370112180327066656302560397857926511911882970264707476870592290411773952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3298977258289850465910784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875 : Int) * 3421065335508280155566809 * (2859346901702323412523524346895141422486110189597699451730641523217945192834651611955750370112180327066656302560397857926511911882970264707476870592290411773952 : Int) = (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875 : Int) * 2965165201738218799304495760433026205495356748361121296556294469426644807667902421792983668263638447205607024157515913770831269777811190680151693259046980108277 * (3298977258289850465910784 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))) = N3.frac (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875) (2859346901702323412523524346895141422486110189597699451730641523217945192834651611955750370112180327066656302560397857926511911882970264707476870592290411773952) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2859346901702323412523524346895141422486110189597699451730641523217945192834651611955750370112180327066656302560397857926511911882970264707476870592290411773952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875 : Int) * (1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976 : Int) = (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875 : Int) * 1 * 2859346901702323412523524346895141422486110189597699451730641523217945192834651611955750370112180327066656302560397857926511911882970264707476870592290411773952 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2)))) = N3.frac (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875) (1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G008082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G008082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G008082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((375050292211 : Int) * 1099511627776 - (750100584421 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G008082P04LogUp - q11EdgeS002G008082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (750100584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (750100584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (750100584421 : Int) = (1 : Int) * 1099511627776 * (750100584421 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082P04LogUp - q11EdgeS002G008082P04LogDown) / q11EdgeS002G008082P04LogDown) = N3.frac (1) (750100584421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2320168012738425010065746231440928944013472805215366375486511399805255648578922928092931896624621290553548915330367778762027079274636280 : Int) * 1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976 - (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875 : Int) * 6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571) * (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) = (-3827090762817608151067052332798311723947957594635681553841905511900332232796797031263731715709901424258864825873465448682513761671840923762569344990672657399885 : Int) * 6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 * 1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) = N3.frac (-3827090762817608151067052332798311723947957594635681553841905511900332232796797031263731715709901424258864825873465448682513761671840923762569344990672657399885) (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3827090762817608151067052332798311723947957594635681553841905511900332232796797031263731715709901424258864825873465448682513761671840923762569344990672657399885 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832) * (4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 : Int) = (4790566892283847693459169927099546774591838419181062151352815154895986406739106817343031863361511382951444705413901471548809493182076172402496646464202052266782208688705085519 : Int) * 10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) + ((q11EdgeS002G008082P04LogK : Rat) * L2.lo)) = N3.frac (4790566892283847693459169927099546774591838419181062151352815154895986406739106817343031863361511382951444705413901471548809493182076172402496646464202052266782208688705085519) (4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2320168012738425010065746231440928944013472805215366375486511399805255648578922928092931896624621290553548915330367778762027079274636280 : Int) * 1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976 + (1157114007978946889101761027219902976368103325472501860398569876618801874762100316669297616752056446630733907174917755017217804521505656439100341796875 : Int) * 6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571) * (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) = (-3827090746618012039361795885373657342869315925482234997226879466320353960133570784594327282339734789730074573043190748233665191430791660461490154843267872243635 : Int) * 6067161651878745463031492705805412429787440893698015851391655950450483616607754643323012539101201877622332314732898300800395558517790571 * 1429673450851161706261762173447570711243055094798849725865320761608972596417325805977875185056090163533328151280198928963255955941485132353738435296145205886976 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) = N3.frac (-3827090746618012039361795885373657342869315925482234997226879466320353960133570784594327282339734789730074573043190748233665191430791660461490154843267872243635) (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (750100584421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3827090746618012039361795885373657342869315925482234997226879466320353960133570784594327282339734789730074573043190748233665191430791660461490154843267872243635 : Int) * 750100584421 + (1 : Int) * 10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832) * (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) = (-3827090746604670209794121236428388280116293566070661772333456879142463779835602849310761658709365774116820130394265711929782041516049045653069001698117323243443 : Int) * 10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 * 750100584421 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) + ((q11EdgeS002G008082P04LogUp - q11EdgeS002G008082P04LogDown) / q11EdgeS002G008082P04LogDown)) = N3.frac (-3827090746604670209794121236428388280116293566070661772333456879142463779835602849310761658709365774116820130394265711929782041516049045653069001698117323243443) (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3827090746604670209794121236428388280116293566070661772333456879142463779835602849310761658709365774116820130394265711929782041516049045653069001698117323243443 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832) * (4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 : Int) = (4790566900014778947508922412699941837858272468307346641683440404799213425631065374765429321128224626162110860308723114921439762363191639052022253895487970507040586762467041201 : Int) * 10007714155958131943832335214132994978701385663591948081057245331262808174921280641845126295392631144733297058961392502742791691590395926476169047073016441208832 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) + ((q11EdgeS002G008082P04LogUp - q11EdgeS002G008082P04LogDown) / q11EdgeS002G008082P04LogDown)) + ((q11EdgeS002G008082P04LogK : Rat) * L2.hi)) = N3.frac (4790566900014778947508922412699941837858272468307346641683440404799213425631065374765429321128224626162110860308723114921439762363191639052022253895487970507040586762467041201) (4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1103778046275 : Int) * 4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 ≤ (4790566892283847693459169927099546774591838419181062151352815154895986406739106817343031863361511382951444705413901471548809493182076172402496646464202052266782208688705085519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 550218321882593107368080147334475804725624990950061746473316683247483774298492567754717650757097656717064601963034218623449541752873952992019311931866488994659044604975775744 rfl
  have hInt115 : (4790566892283847693459169927099546774591838419181062151352815154895986406739106817343031863361511382951444705413901471548809493182076172402496646464202052266782208688705085519 : Int) * 1099511627776 < ((1103778046275 : Int)+1) * 4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4221831656353668233646941755766966045317378884587785811098688269785395184842895677754013378463784351231475636875825579208463305570732503037953263767470727005340955395024224255 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) + ((q11EdgeS002G008082P04LogK : Rat) * L2.lo))) = N3.frac (1103778046275) 1099511627776 := root129_rdn_cert (1103778046275 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1103778048057 : Int)-1) * 4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 < (4790566900014778947508922412699941837858272468307346641683440404799213425631065374765429321128224626162110860308723114921439762363191639052022253895487970507040586762467041201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1778014447697492292006447404417945815927533208331862655676421348851314891719022906227846320341965954083194407789804073923981753639517288579204024625623523698294332461967998975 rfl
  have hInt119 : (4790566900014778947508922412699941837858272468307346641683440404799213425631065374765429321128224626162110860308723114921439762363191639052022253895487970507040586762467041201 : Int) * 1099511627776 ≤ (1103778048057 : Int) * 4772049978236261341015021903101441850043003875537847557572004953032878959141388245508731029220882007948540238838859797831912847323606456029972575699337216000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2994035530538769049008574498683496034115470667205984901895583604181564067422365339280884708878916053865345831049055723907931093684089167450768551073713692301705667538032001024 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) + ((q11EdgeS002G008082P04LogUp - q11EdgeS002G008082P04LogDown) / q11EdgeS002G008082P04LogDown)) + ((q11EdgeS002G008082P04LogK : Rat) * L2.hi))) = N3.frac (1103778048057) 1099511627776 := root129_rup_cert (1103778048057 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082P04LogPositive.lo = N3.frac (1103778046275) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G008082P04LogPositive.hi = N3.frac (1103778048057) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1103778046275 : Int) * 1099511627776 = (1103778046275 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) + ((q11EdgeS002G008082P04LogK : Rat) * L2.lo))) = q11EdgeS002G008082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1103778048057 : Int) * 1099511627776 = (1103778048057 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082P04LogY * q11EdgeS002G008082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082P04LogY) * q11EdgeS002G008082P04LogP6) / ((1 : Rat) - (q11EdgeS002G008082P04LogY ^ 2))))) + ((q11EdgeS002G008082P04LogUp - q11EdgeS002G008082P04LogDown) / q11EdgeS002G008082P04LogDown)) + ((q11EdgeS002G008082P04LogK : Rat) * L2.hi))) = q11EdgeS002G008082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082P04LogValue : QI := ⟨((1103778046275 : Rat) / 1099511627776), ((1103778048057 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082P04LogValue_exact : logI q11EdgeS002G008082P04LogArgument = q11EdgeS002G008082P04LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P04LogArgument q11EdgeS002G008082P04LogK q11EdgeS002G008082P04LogPositive q11EdgeS002G008082P04LogValue q11EdgeS002G008082P04LogK_exact q11EdgeS002G008082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P04LogArgument = N3.frac (68853304383301055217754852230843516931588201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (68853304383301055217754852230843516931588201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68853304383301055217754852230843516931588200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P04LogPositive.lo = N3.frac (1103778046275) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G008082P04LogPositive.hi = N3.frac (1103778048057) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G008082P04LogValue.lo = N3.frac (1103778046275) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G008082P04LogValue.hi = N3.frac (1103778048057) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1103778046275 : Int) * 1099511627776 = (1103778046275 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G008082P04LogPositive.lo = q11EdgeS002G008082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1103778048057 : Int) * 1099511627776 = (1103778048057 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G008082P04LogPositive.hi = q11EdgeS002G008082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P04AtanMagnitude : Rat := ((8261197724096756232851 : Rat) / 778406414850000000000)
def q11EdgeS002G008082P04AtanReduced : Rat := ((778406414850000000000 : Rat) / 8261197724096756232851)
def q11EdgeS002G008082P04AtanRatio : Rat := ((778406414850000000000 : Rat) / 8261197724096756232851)
def q11EdgeS002G008082P04AtanDown : Rat := ((103600825551 : Rat) / 1099511627776)
def q11EdgeS002G008082P04AtanUp : Rat := ((6475051597 : Rat) / 68719476736)
def q11EdgeS002G008082P04AtanIndex : Nat := 0
theorem q11EdgeS002G008082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P04AtanArgument = q11EdgeS002G008082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P04AtanArgument = N3.frac (8261197724096756232851) (778406414850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (0 : Int) * 778406414850000000000 ≤ (8261197724096756232851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8261197724096756232851 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P04AtanMagnitude = N3.frac (8261197724096756232851) (778406414850000000000) := rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8261197724096756232851 : Int) * 778406414850000000000 = (8261197724096756232851 : Int) * 778406414850000000000 := rfl
  have hBridge11 : q11EdgeS002G008082P04AtanArgument = q11EdgeS002G008082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P04AtanMagnitude = q11EdgeS002G008082P04AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P04AtanMagnitude = N3.frac (8261197724096756232851) (778406414850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (1 : Int) * 778406414850000000000 < (8261197724096756232851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7482791309246756232850 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 778406414850000000000 * (8261197724096756232851 : Int) = (778406414850000000000 : Int) * 1 * (8261197724096756232851 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P04AtanMagnitude) = N3.frac (778406414850000000000) (8261197724096756232851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P04AtanReduced = N3.frac (778406414850000000000) (8261197724096756232851) := rfl
  have hInt14 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (778406414850000000000 : Int) * 8261197724096756232851 = (778406414850000000000 : Int) * 8261197724096756232851 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P04AtanMagnitude) = q11EdgeS002G008082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P04AtanIndex_exact : atIdx q11EdgeS002G008082P04AtanReduced = q11EdgeS002G008082P04AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P04AtanReduced = N3.frac (778406414850000000000) (8261197724096756232851) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8261197724096756232851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8261197724096756232850 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (778406414850000000000 : Int) * 8 < (1 : Int) * 8261197724096756232851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2033946405296756232850 rfl
  have hBridge13 : q11EdgeS002G008082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082P04AtanIndex]
theorem q11EdgeS002G008082P04AtanRatio_exact : (q11EdgeS002G008082P04AtanReduced - (q11EdgeS002G008082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P04AtanReduced * ((q11EdgeS002G008082P04AtanIndex : Rat) / 4)) = q11EdgeS002G008082P04AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P04AtanReduced = N3.frac (778406414850000000000) (8261197724096756232851) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((778406414850000000000 : Int) * 1 - (0 : Int) * 8261197724096756232851) * (8261197724096756232851 : Int) = (778406414850000000000 : Int) * 8261197724096756232851 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082P04AtanReduced - ((q11EdgeS002G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (778406414850000000000) (8261197724096756232851) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778406414850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8261197724096756232851 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082P04AtanReduced * ((q11EdgeS002G008082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P04AtanReduced * ((q11EdgeS002G008082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (778406414850000000000 : Int) * 1 * (8261197724096756232851 : Int) = (778406414850000000000 : Int) * 8261197724096756232851 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P04AtanReduced - ((q11EdgeS002G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P04AtanReduced * ((q11EdgeS002G008082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (778406414850000000000) (8261197724096756232851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P04AtanRatio = N3.frac (778406414850000000000) (8261197724096756232851) := rfl
  have hInt35 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8261197724096756232851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (778406414850000000000 : Int) * 8261197724096756232851 = (778406414850000000000 : Int) * 8261197724096756232851 := rfl
  have hBridge38 : ((q11EdgeS002G008082P04AtanReduced - ((q11EdgeS002G008082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P04AtanReduced * ((q11EdgeS002G008082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P04AtanDown_exact : rdn q11EdgeS002G008082P04AtanRatio = q11EdgeS002G008082P04AtanDown := by
  have hBridge1 : q11EdgeS002G008082P04AtanRatio = N3.frac (778406414850000000000) (8261197724096756232851) := rfl
  have hInt2 : 0 < (8261197724096756232851 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (103600825551 : Int) * 8261197724096756232851 ≤ (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6537567349031613624099 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 < ((103600825551 : Int)+1) * 8261197724096756232851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1723630375065142608751 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P04AtanRatio) = N3.frac (103600825551) 1099511627776 := root129_rdn_cert (103600825551 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103600825551 : Int) * 1099511627776 = (103600825551 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P04AtanRatio) = q11EdgeS002G008082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P04AtanUp_exact : rup q11EdgeS002G008082P04AtanRatio = q11EdgeS002G008082P04AtanUp := by
  have hBridge1 : q11EdgeS002G008082P04AtanRatio = N3.frac (778406414850000000000) (8261197724096756232851) := rfl
  have hInt2 : 0 < (8261197724096756232851 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((103600825552 : Int)-1) * 8261197724096756232851 < (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6537567349031613624098 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 ≤ (103600825552 : Int) * 8261197724096756232851 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1723630375065142608752 rfl
  have hBridge5 : (rup q11EdgeS002G008082P04AtanRatio) = N3.frac (103600825552) 1099511627776 := root129_rup_cert (103600825552 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P04AtanUp = N3.frac (6475051597) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (103600825552 : Int) * 68719476736 = (6475051597 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P04AtanRatio) = q11EdgeS002G008082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P04AtanH0 : Rat := ((991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G008082P04AtanH1 : Rat := ((818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G008082P04AtanH2 : Rat := ((135190381430070048050264456203084910894580287898149623186798187391330999677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G008082P04AtanH3 : Rat := ((15966311293263549769600973721434913260487503180615 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G008082P04AtanH4 : Rat := ((13201585836267282311685527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P04AtanP1 : Rat := ((10733131054848734453601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082P04AtanP2 : Rat := ((115200102240558307157809580623637388021867201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082P04AtanP3 : Rat := ((1236457794879885640683076079097044177503556321465054135080518240801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082P04AtanP4 : Rat := ((13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082P04AtanP5 : Rat := ((142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082P04AtanP6 : Rat := ((1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082P04AtanH6_exact : hsum (-q11EdgeS002G008082P04AtanDown ^ 2) 6 0 = q11EdgeS002G008082P04AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge8 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (-10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P04AtanH5_exact : hsum (-q11EdgeS002G008082P04AtanDown ^ 2) 5 1 = q11EdgeS002G008082P04AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge8 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (-10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10733131054848734453601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH6)) = q11EdgeS002G008082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P04AtanDown ^ 2) 5 0 q11EdgeS002G008082P04AtanH6 q11EdgeS002G008082P04AtanH5 q11EdgeS002G008082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0e4c506b41e1bd6f : q11EdgeS002G008082P04AtanH4 = N3.frac (13201585836267282311685527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanH4_exact : hsum (-q11EdgeS002G008082P04AtanDown ^ 2) 4 2 = q11EdgeS002G008082P04AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge8 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (-10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P04AtanH4 = N3.frac (13201585836267282311685527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e4c506b41e1bd6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10733131054848734453601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10733131054848734453601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH5) = N3.frac (-10733131054848734453601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10733131054848734453601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13201585836267282311685527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH5)) = N3.frac (13201585836267282311685527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13201585836267282311685527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13201585836267282311685527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH5)) = q11EdgeS002G008082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P04AtanDown ^ 2) 4 1 q11EdgeS002G008082P04AtanH5 q11EdgeS002G008082P04AtanH4 q11EdgeS002G008082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ac33f69565b0bc22 : q11EdgeS002G008082P04AtanH3 = N3.frac (15966311293263549769600973721434913260487503180615) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanH3_exact : hsum (-q11EdgeS002G008082P04AtanDown ^ 2) 3 3 = q11EdgeS002G008082P04AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge8 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (-10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P04AtanH3 = N3.frac (15966311293263549769600973721434913260487503180615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac33f69565b0bc22
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P04AtanH4 = N3.frac (13201585836267282311685527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0e4c506b41e1bd6f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10733131054848734453601 : Int) * (13201585836267282311685527 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15743816768054618662794205492028565103964970303 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH4) = N3.frac (-15743816768054618662794205492028565103964970303) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15743816768054618662794205492028565103964970303 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15966311293263549769600973721434913260487503180615 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH4)) = N3.frac (15966311293263549769600973721434913260487503180615) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15966311293263549769600973721434913260487503180615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15966311293263549769600973721434913260487503180615 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH4)) = q11EdgeS002G008082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P04AtanDown ^ 2) 3 2 q11EdgeS002G008082P04AtanH4 q11EdgeS002G008082P04AtanH3 q11EdgeS002G008082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a183c9c85da7de2d : q11EdgeS002G008082P04AtanH2 = N3.frac (135190381430070048050264456203084910894580287898149623186798187391330999677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanH2_exact : hsum (-q11EdgeS002G008082P04AtanDown ^ 2) 2 4 = q11EdgeS002G008082P04AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge8 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (-10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P04AtanH2 = N3.frac (135190381430070048050264456203084910894580287898149623186798187391330999677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a183c9c85da7de2d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P04AtanH3 = N3.frac (15966311293263549769600973721434913260487503180615) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ac33f69565b0bc22
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10733131054848734453601 : Int) * (15966311293263549769600973721434913260487503180615 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-171368511573109065529890270823962964827194432254607317713098021640144615 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH3) = N3.frac (-171368511573109065529890270823962964827194432254607317713098021640144615) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-171368511573109065529890270823962964827194432254607317713098021640144615 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135190381430070048050264456203084910894580287898149623186798187391330999677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH3)) = N3.frac (135190381430070048050264456203084910894580287898149623186798187391330999677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135190381430070048050264456203084910894580287898149623186798187391330999677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135190381430070048050264456203084910894580287898149623186798187391330999677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH3)) = q11EdgeS002G008082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P04AtanDown ^ 2) 2 3 q11EdgeS002G008082P04AtanH3 q11EdgeS002G008082P04AtanH2 q11EdgeS002G008082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e11f593af9856e84 : q11EdgeS002G008082P04AtanH1 = N3.frac (818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanH1_exact : hsum (-q11EdgeS002G008082P04AtanDown ^ 2) 1 5 = q11EdgeS002G008082P04AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge8 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (-10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P04AtanH1 = N3.frac (818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e11f593af9856e84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P04AtanH2 = N3.frac (135190381430070048050264456203084910894580287898149623186798187391330999677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a183c9c85da7de2d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10733131054848734453601 : Int) * (135190381430070048050264456203084910894580287898149623186798187391330999677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1451016081243930496638726867008850606340519275274609482526083361095197202958311193132991702486877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH2) = N3.frac (-1451016081243930496638726867008850606340519275274609482526083361095197202958311193132991702486877) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1451016081243930496638726867008850606340519275274609482526083361095197202958311193132991702486877 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH2)) = N3.frac (818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH2)) = q11EdgeS002G008082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P04AtanDown ^ 2) 1 4 q11EdgeS002G008082P04AtanH2 q11EdgeS002G008082P04AtanH1 q11EdgeS002G008082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78d91ad76758ce30 : q11EdgeS002G008082P04AtanH0 = N3.frac (991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanH0_exact : hsum (-q11EdgeS002G008082P04AtanDown ^ 2) 0 6 = q11EdgeS002G008082P04AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge8 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (-10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P04AtanH0 = N3.frac (991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78d91ad76758ce30
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P04AtanH1 = N3.frac (818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e11f593af9856e84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10733131054848734453601 : Int) * (818001960585818590232167176274251012303019683281487487982032768928269002816671678179441428363121129 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2926574082030266663297908689479554028276563368151434173368223021340186322946281246819469981963790571055532187080264411843 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH1) = N3.frac (-2926574082030266663297908689479554028276563368151434173368223021340186322946281246819469981963790571055532187080264411843) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2926574082030266663297908689479554028276563368151434173368223021340186322946281246819469981963790571055532187080264411843 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH1)) = N3.frac (991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P04AtanDown ^ 2)) * q11EdgeS002G008082P04AtanH1)) = q11EdgeS002G008082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P04AtanDown ^ 2) 0 5 q11EdgeS002G008082P04AtanH1 q11EdgeS002G008082P04AtanH0 q11EdgeS002G008082P04AtanH1_exact hBridge33
theorem q11EdgeS002G008082P04AtanP0_exact : (q11EdgeS002G008082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P04AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ad3cda524d191f19 : q11EdgeS002G008082P04AtanP1 = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanP1_exact : (q11EdgeS002G008082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P04AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P04AtanP1 = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad3cda524d191f19
  have hBridge2 : q11EdgeS002G008082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge10 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10733131054848734453601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P04AtanP0 * (q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10733131054848734453601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10733131054848734453601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P04AtanP0 * (q11EdgeS002G008082P04AtanDown ^ 2)) = q11EdgeS002G008082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04AtanDown ^ 2) 0 q11EdgeS002G008082P04AtanP0 q11EdgeS002G008082P04AtanP1 q11EdgeS002G008082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b5c4662469094c4 : q11EdgeS002G008082P04AtanP2 = N3.frac (115200102240558307157809580623637388021867201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanP2_exact : (q11EdgeS002G008082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P04AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P04AtanP2 = N3.frac (115200102240558307157809580623637388021867201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b5c4662469094c4
  have hBridge2 : q11EdgeS002G008082P04AtanP1 = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ad3cda524d191f19
  have hBridge3 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge10 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10733131054848734453601 : Int) * (10733131054848734453601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (115200102240558307157809580623637388021867201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P04AtanP1 * (q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (115200102240558307157809580623637388021867201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115200102240558307157809580623637388021867201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (115200102240558307157809580623637388021867201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P04AtanP1 * (q11EdgeS002G008082P04AtanDown ^ 2)) = q11EdgeS002G008082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04AtanDown ^ 2) 1 q11EdgeS002G008082P04AtanP1 q11EdgeS002G008082P04AtanP2 q11EdgeS002G008082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a629a5218c21eaa2 : q11EdgeS002G008082P04AtanP3 = N3.frac (1236457794879885640683076079097044177503556321465054135080518240801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanP3_exact : (q11EdgeS002G008082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P04AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P04AtanP3 = N3.frac (1236457794879885640683076079097044177503556321465054135080518240801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a629a5218c21eaa2
  have hBridge2 : q11EdgeS002G008082P04AtanP2 = N3.frac (115200102240558307157809580623637388021867201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4b5c4662469094c4
  have hBridge3 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge10 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115200102240558307157809580623637388021867201 : Int) * (10733131054848734453601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1236457794879885640683076079097044177503556321465054135080518240801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P04AtanP2 * (q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (1236457794879885640683076079097044177503556321465054135080518240801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1236457794879885640683076079097044177503556321465054135080518240801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1236457794879885640683076079097044177503556321465054135080518240801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P04AtanP2 * (q11EdgeS002G008082P04AtanDown ^ 2)) = q11EdgeS002G008082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04AtanDown ^ 2) 2 q11EdgeS002G008082P04AtanP2 q11EdgeS002G008082P04AtanP3 q11EdgeS002G008082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_40acd21fc4c54d34 : q11EdgeS002G008082P04AtanP4 = N3.frac (13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanP4_exact : (q11EdgeS002G008082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P04AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P04AtanP4 = N3.frac (13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40acd21fc4c54d34
  have hBridge2 : q11EdgeS002G008082P04AtanP3 = N3.frac (1236457794879885640683076079097044177503556321465054135080518240801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a629a5218c21eaa2
  have hBridge3 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge10 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1236457794879885640683076079097044177503556321465054135080518240801 : Int) * (10733131054848734453601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P04AtanP3 * (q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P04AtanP3 * (q11EdgeS002G008082P04AtanDown ^ 2)) = q11EdgeS002G008082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04AtanDown ^ 2) 3 q11EdgeS002G008082P04AtanP3 q11EdgeS002G008082P04AtanP4 q11EdgeS002G008082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d1a6a848eef0946d : q11EdgeS002G008082P04AtanP5 = N3.frac (142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanP5_exact : (q11EdgeS002G008082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P04AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P04AtanP5 = N3.frac (142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1a6a848eef0946d
  have hBridge2 : q11EdgeS002G008082P04AtanP4 = N3.frac (13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_40acd21fc4c54d34
  have hBridge3 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge10 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13271063556235087100922286711471561533573651796802218643756793349908112229500150479574401 : Int) * (10733131054848734453601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P04AtanP4 * (q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P04AtanP4 * (q11EdgeS002G008082P04AtanDown ^ 2)) = q11EdgeS002G008082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04AtanDown ^ 2) 4 q11EdgeS002G008082P04AtanP4 q11EdgeS002G008082P04AtanP5 q11EdgeS002G008082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_528070336d1213f7 : q11EdgeS002G008082P04AtanP6 = N3.frac (1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanP6_exact : (q11EdgeS002G008082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P04AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P04AtanP6 = N3.frac (1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_528070336d1213f7
  have hBridge2 : q11EdgeS002G008082P04AtanP5 = N3.frac (142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d1a6a848eef0946d
  have hBridge3 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (103600825551 : Int) * (103600825551 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10733131054848734453601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P04AtanDown ^ 2) = (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanDown) := pow_two q11EdgeS002G008082P04AtanDown
  have hBridge10 : (q11EdgeS002G008082P04AtanDown ^ 2) = N3.frac (10733131054848734453601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (142440064386298097563409158130892875289095504613288673796052964847032904690731372046655192207177511343761868001 : Int) * (10733131054848734453601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P04AtanP5 * (q11EdgeS002G008082P04AtanDown ^ 2)) = N3.frac (1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P04AtanP5 * (q11EdgeS002G008082P04AtanDown ^ 2)) = q11EdgeS002G008082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P04AtanDown ^ 2) 5 q11EdgeS002G008082P04AtanP5 q11EdgeS002G008082P04AtanP6 q11EdgeS002G008082P04AtanP5_exact hBridge19
def q11EdgeS002G008082P04AtanSeries : QI := ⟨((1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Rat) / (5005 * 2 ^ 520)), ((1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G008082P04AtanShifted : QI := ⟨((1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Rat) / (5005 * 2 ^ 520)), ((1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G008082P04AtanPositive : QI := ⟨((483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173 : Rat) / (95462799072265625 * 2 ^ 520)), ((483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G008082P04AtanValue : QI := ⟨((1623812975277 : Rat) / 1099511627776), ((1623812975279 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_05fd88720e2ebaca : q11EdgeS002G008082P04AtanSeries.lo = N3.frac (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_823ce3ef56a2f3ba : q11EdgeS002G008082P04AtanSeries.hi = N3.frac (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanSeries_exact : atser q11EdgeS002G008082P04AtanRatio = q11EdgeS002G008082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P04AtanRatio q11EdgeS002G008082P04AtanDown q11EdgeS002G008082P04AtanUp q11EdgeS002G008082P04AtanH0 q11EdgeS002G008082P04AtanP6 q11EdgeS002G008082P04AtanSeries
    q11EdgeS002G008082P04AtanDown_exact q11EdgeS002G008082P04AtanUp_exact q11EdgeS002G008082P04AtanH0_exact q11EdgeS002G008082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P04AtanDown = N3.frac (103600825551) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P04AtanUp = N3.frac (6475051597) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G008082P04AtanH0 = N3.frac (991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_78d91ad76758ce30
  have hBridge7 : q11EdgeS002G008082P04AtanP6 = N3.frac (1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_528070336d1213f7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (103600825551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 103600825551 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (103600825551 : Int) * (991239628981429540354230972531680017588660166871099618266435629246809148153537578685593991030889274531767189022427520537917 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (102693243881343045628836797730015654323155393623835341055563690664169588081245560452929158941605018383162559757658155781790208797917267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanH0) = N3.frac (102693243881343045628836797730015654323155393623835341055563690664169588081245560452929158941605018383162559757658155781790208797917267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (103600825551 : Int) * (1528827878519229353276744544469268777789762959083443233808357076986434168725813688194738181252282688331776212903344711371687821121601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (158387830339976100427782561776751676528328215677645353318190906898787843107708723861190978432036757514397650642970850667236675876450278358827151 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanP6) = N3.frac (158387830339976100427782561776751676528328215677645353318190906898787843107708723861190978432036757514397650642970850667236675876450278358827151) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (158387830339976100427782561776751676528328215677645353318190906898787843107708723861190978432036757514397650642970850667236675876450278358827151 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (158387830339976100427782561776751676528328215677645353318190906898787843107708723861190978432036757514397650642970850667236675876450278358827151 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanP6) / (13 : Rat)) = N3.frac (158387830339976100427782561776751676528328215677645353318190906898787843107708723861190978432036757514397650642970850667236675876450278358827151) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((102693243881343045628836797730015654323155393623835341055563690664169588081245560452929158941605018383162559757658155781790208797917267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (158387830339976100427782561776751676528328215677645353318190906898787843107708723861190978432036757514397650642970850667236675876450278358827151 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanH0) - ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanP6) / (13 : Rat))) = N3.frac (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((102693243881343045628836797730015654323155393623835341055563690664169588081245560452929158941605018383162559757658155781790208797917267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (158387830339976100427782561776751676528328215677645353318190906898787843107708723861190978432036757514397650642970850667236675876450278358827151 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1613930682365850351203996681445337917571746537375502958982305216843032141770647125336163343038443355440183837460749806555594210126485272846496950277299413686031 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanH0) + ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanP6) / (13 : Rat))) = N3.frac (1613930682365850351203996681445337917571746537375502958982305216843032141770647125336163343038443355440183837460749806555594210126485272846496950277299413686031) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6475051597 : Int) * 1099511627776 - (103600825551 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G008082P04AtanUp - q11EdgeS002G008082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1613930682365850351203996681445337917571746537375502958982305216843032141770647125336163343038443355440183837460749806555594210126485272846496950277299413686031 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanH0) + ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P04AtanUp - q11EdgeS002G008082P04AtanDown)) = N3.frac (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082P04AtanSeries.lo = N3.frac (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05fd88720e2ebaca
  have hBridge52 : q11EdgeS002G008082P04AtanSeries.hi = N3.frac (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_823ce3ef56a2f3ba
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanH0) - ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanP6) / (13 : Rat))) = q11EdgeS002G008082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanH0) + ((q11EdgeS002G008082P04AtanDown * q11EdgeS002G008082P04AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P04AtanUp - q11EdgeS002G008082P04AtanDown)) = q11EdgeS002G008082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9457161a63ff3d75 : q11EdgeS002G008082P04AtanShifted.lo = N3.frac (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6fe1ee9a900f34dc : q11EdgeS002G008082P04AtanShifted.hi = N3.frac (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanShifted_exact : atanS q11EdgeS002G008082P04AtanReduced = q11EdgeS002G008082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P04AtanReduced q11EdgeS002G008082P04AtanRatio q11EdgeS002G008082P04AtanIndex q11EdgeS002G008082P04AtanSeries q11EdgeS002G008082P04AtanShifted
    q11EdgeS002G008082P04AtanIndex_exact q11EdgeS002G008082P04AtanRatio_exact q11EdgeS002G008082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P04AtanSeries.lo = N3.frac (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05fd88720e2ebaca
  have hBridge5 : q11EdgeS002G008082P04AtanSeries.hi = N3.frac (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_823ce3ef56a2f3ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082P04AtanSeries.lo) = N3.frac (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082P04AtanSeries.hi) = N3.frac (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082P04AtanShifted.lo = N3.frac (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9457161a63ff3d75
  have hBridge17 : q11EdgeS002G008082P04AtanShifted.hi = N3.frac (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fe1ee9a900f34dc
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082P04AtanSeries.lo) = q11EdgeS002G008082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082P04AtanSeries.hi) = q11EdgeS002G008082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4f49c0a1f6fe77a8 : q11EdgeS002G008082P04AtanPositive.lo = N3.frac (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5632c55f1d74d54 : q11EdgeS002G008082P04AtanPositive.hi = N3.frac (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P04AtanPositive_exact : atanP q11EdgeS002G008082P04AtanMagnitude = q11EdgeS002G008082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P04AtanMagnitude q11EdgeS002G008082P04AtanReduced q11EdgeS002G008082P04AtanShifted q11EdgeS002G008082P04AtanPositive
    q11EdgeS002G008082P04AtanReduced_exact q11EdgeS002G008082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P04AtanMagnitude = N3.frac (8261197724096756232851) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (1 : Int) * 778406414850000000000 < (8261197724096756232851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7482791309246756232850 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P04AtanShifted.lo = N3.frac (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9457161a63ff3d75
  have hBridge24 : q11EdgeS002G008082P04AtanShifted.hi = N3.frac (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6fe1ee9a900f34dc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1613930682381474702698328222563402811706861334735774692686343397453082222353572110888956269967145487486016614776404740345856850274076989964771788145257396016911 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P04AtanShifted.hi) = N3.frac (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1613930682365728392574634899848008524999178438584576146256233429920977134772335058696970407321070238386791169157463720364599122571471500606072083562963116779761 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P04AtanShifted.lo) = N3.frac (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P04AtanPositive.lo = N3.frac (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f49c0a1f6fe77a8
  have hBridge46 : q11EdgeS002G008082P04AtanPositive.hi = N3.frac (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5632c55f1d74d54
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P04AtanShifted.hi) = q11EdgeS002G008082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P04AtanShifted.lo) = q11EdgeS002G008082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P04AtanValue_exact : atanI q11EdgeS002G008082P04AtanArgument = q11EdgeS002G008082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P04AtanArgument q11EdgeS002G008082P04AtanMagnitude q11EdgeS002G008082P04AtanPositive q11EdgeS002G008082P04AtanValue
    q11EdgeS002G008082P04AtanMagnitude_exact q11EdgeS002G008082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P04AtanArgument = N3.frac (8261197724096756232851) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (0 : Int) * 778406414850000000000 ≤ (8261197724096756232851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8261197724096756232851 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P04AtanPositive.lo = N3.frac (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f49c0a1f6fe77a8
  have hBridge10 : q11EdgeS002G008082P04AtanPositive.hi = N3.frac (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c5632c55f1d74d54
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1623812975277 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 306186325134075608606644258639734169292396118487256428779320786137922589048282204843120695587469784829649855778912498649398403755728353601299204546405758968901416527748661248 rfl
  have hInt13 : (483913892494177644441707190442096403372808281390704824637222929705837932267679910030061106093617039590095492176453495873621396903636397270738911850728278419812074093141656173 : Int) * 1099511627776 < ((1623812975277 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21480074716328192581676030012708505844489750321654356647956679808500403971825718100694640654353221301153901302256264458624243624514774243338981065290778631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P04AtanPositive.lo) = N3.frac (1623812975277) 1099511627776 := root129_rdn_cert (1623812975277 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1623812975279 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 308743984770273881945765393240537122925760726399752155819023226396706592087229407399589110610779086721377977257918129828782594978575844126957059437664198847319828135344603135 rfl
  have hInt17 : (483913892494477981474208203309790848806737608972104827671074434541446380229797778000051740472590779604198599116202593127428677402119890953502759077007360408010446600789982611 : Int) * 1099511627776 ≤ (1623812975279 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18922415080129919242554895411905552211125142409158629608254239549716400932878515544226225631043919409425779823250633279240052401667283717681126174032338752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G008082P04AtanPositive.hi) = N3.frac (1623812975279) 1099511627776 := root129_rup_cert (1623812975279 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P04AtanValue.lo = N3.frac (1623812975277) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082P04AtanValue.hi = N3.frac (1623812975279) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1623812975277 : Int) * 1099511627776 = (1623812975277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P04AtanPositive.lo) = q11EdgeS002G008082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1623812975279 : Int) * 1099511627776 = (1623812975279 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P04AtanPositive.hi) = q11EdgeS002G008082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P04 : EV := ⟨⟨((-649006919839 : Rat) / 1099511627776), ((-649006918373 : Rat) / 1099511627776)⟩, ⟨((1103778046275 : Rat) / 2199023255552), ((1103778048057 : Rat) / 2199023255552)⟩, ⟨((1623812975277 : Rat) / 1099511627776), ((1623812975279 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082P04AtU_exact : edge q11EdgeS002G008082P04U q11EdgeS002G008082Y = q11EdgeS002G008082P04 := by
  refine q11Edge082_exact q11EdgeS002G008082P04U q11EdgeS002G008082Y q11EdgeS002G008082P04LogArgument q11EdgeS002G008082P04AtanArgument q11EdgeS002G008082P04LogValue q11EdgeS002G008082P04AtanValue q11EdgeS002G008082P04
    q11EdgeS002G008082P04LogArgument_exact q11EdgeS002G008082P04AtanArgument_exact q11EdgeS002G008082P04LogValue_exact q11EdgeS002G008082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P04U = N3.frac (8261197724096756232851) (5023108504669233245000) := rfl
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
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (8261197724096756232851 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8261197724096756232851 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P04LogValue.lo = N3.frac (1103778046275) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G008082P04LogValue.hi = N3.frac (1103778048057) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1103778046275 : Int) * (2199023255552 : Int) = (1103778046275 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.lo) = N3.frac (1103778046275) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1103778048057 : Int) * (2199023255552 : Int) = (1103778048057 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.hi) = N3.frac (1103778048057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P04AtanValue.lo = N3.frac (1623812975277) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082P04AtanValue.hi = N3.frac (1623812975279) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1103778046275 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1095245209277 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1095245209277) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8261197724096756232851 : Int) * (-1095245209277 : Int) * (11045932416928675883351529226240000 : Int) = (-9048037230207027886045747637358727 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9048037230207027886045747637358727) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1623812975277 : Int) * (8629634700725528033868382208 : Int) = (1974978806987939461974140625 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P04AtanValue.lo) = N3.frac (1974978806987939461974140625) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9048037230207027886045747637358727 : Int) * 8629634700725528033868382208 + (1974978806987939461974140625 : Int) * 11045932416928675883351529226240000) * (11045932416928675883351529226240000 : Int) = (-6520064357262465374718847637358727 : Int) * 11045932416928675883351529226240000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P04AtanValue.lo)) = N3.frac (-6520064357262465374718847637358727) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1103778048057 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1095245207495 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1095245207495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8261197724096756232851 : Int) * (-1095245207495 : Int) * (2209186483385735176670305845248000 : Int) = (-1809607443097114708341065606083649 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1809607443097114708341065606083649) (2209186483385735176670305845248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1623812975279 : Int) * (8629634700725528033868382208 : Int) = (1974978806990371982020546875 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P04AtanValue.hi) = N3.frac (1974978806990371982020546875) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2209186483385735176670305845248000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1809607443097114708341065606083649 : Int) * 8629634700725528033868382208 + (1974978806990371982020546875 : Int) * 2209186483385735176670305845248000) * (2209186483385735176670305845248000 : Int) = (-1304012868507579480943805606083649 : Int) * 2209186483385735176670305845248000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P04AtanValue.hi)) = N3.frac (-1304012868507579480943805606083649) (2209186483385735176670305845248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11045932416928675883351529226240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-649006919839 : Int) * 11045932416928675883351529226240000 ≤ (-6520064357262465374718847637358727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2708164182780479093183702366158848 rfl
  have hInt80 : (-6520064357262465374718847637358727 : Int) * 1099511627776 < ((-649006919839 : Int)+1) * 11045932416928675883351529226240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8337768234148196790167826860081151 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P04AtanValue.lo))) = N3.frac (-649006919839) 1099511627776 := root129_rdn_cert (-649006919839 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2209186483385735176670305845248000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-649006918373 : Int)-1) * 2209186483385735176670305845248000 < (-1304012868507579480943805606083649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2050174075024780087336651378917375 rfl
  have hInt84 : (-1304012868507579480943805606083649 : Int) * 1099511627776 ≤ (-649006918373 : Int) * 2209186483385735176670305845248000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159012408360955089333654466330624 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P04AtanValue.hi))) = N3.frac (-649006918373) 1099511627776 := root129_rup_cert (-649006918373 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P04.g.lo = N3.frac (-649006919839) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-649006919839 : Int) * 1099511627776 = (-649006919839 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P04AtanValue.lo))) = q11EdgeS002G008082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P04.g.hi = N3.frac (-649006918373) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-649006918373 : Int) * 1099511627776 = (-649006918373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P04AtanValue.hi))) = q11EdgeS002G008082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P04.l.lo = N3.frac (1103778046275) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1103778046275 : Int) * 2199023255552 = (1103778046275 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.lo) = q11EdgeS002G008082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P04.l.hi = N3.frac (1103778048057) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1103778048057 : Int) * 2199023255552 = (1103778048057 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P04LogValue.hi) = q11EdgeS002G008082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P04.a.lo = N3.frac (1623812975277) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1623812975277 : Int) * 1099511627776 = (1623812975277 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082P04AtanValue.lo = q11EdgeS002G008082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P04.a.hi = N3.frac (1623812975279) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1623812975279 : Int) * 1099511627776 = (1623812975279 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082P04AtanValue.hi = q11EdgeS002G008082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P04_exact : edge (q11EdgeS002G008082X - pinnedEdge 4) q11EdgeS002G008082Y = q11EdgeS002G008082P04 := by
  rw [q11EdgeS002G008082P04U_exact]
  exact q11EdgeS002G008082P04AtU_exact

end Li2Lean.P0.Q11Data
end
