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
def q11EdgeS002G008082F04U : Rat := ((34632517373610230769101 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082F04LogArgument : Rat := ((1200017176180094106854753949774903597976348201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082F04AtanArgument : Rat := ((34632517373610230769101 : Rat) / 778406414850000000000)
theorem q11EdgeS002G008082F04U_exact : q11EdgeS002G008082X + frequencyEdge 4 = q11EdgeS002G008082F04U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 2 + (9 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (34632517373610230769101 : Int) * 5023108504669233245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G008082X + frequencyEdge 4) = N3.frac (34632517373610230769101) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082F04U = N3.frac (34632517373610230769101) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34632517373610230769101 : Int) * 5023108504669233245000 = (34632517373610230769101 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X + frequencyEdge 4) = q11EdgeS002G008082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082F04LogArgument_exact : q11EdgeS002G008082F04U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082F04LogArgument := by
  have hBridge1 : q11EdgeS002G008082F04U = N3.frac (34632517373610230769101) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34632517373610230769101 : Int) * (34632517373610230769101 : Int) * (25231619049680380424685904096213230025000000 : Int) = (1199411259633414476554231449774903597976348201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082F04U * q11EdgeS002G008082F04U) = N3.frac (1199411259633414476554231449774903597976348201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04U ^ 2) = (q11EdgeS002G008082F04U * q11EdgeS002G008082F04U) := pow_two q11EdgeS002G008082F04U
  have hBridge8 : (q11EdgeS002G008082F04U ^ 2) = N3.frac (1199411259633414476554231449774903597976348201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1199411259633414476554231449774903597976348201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (1200017176180094106854753949774903597976348201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082F04U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (1200017176180094106854753949774903597976348201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082F04LogArgument = N3.frac (1200017176180094106854753949774903597976348201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1200017176180094106854753949774903597976348201 : Int) * 25231619049680380424685904096213230025000000 = (1200017176180094106854753949774903597976348201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082F04U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082F04AtanArgument_exact : q11EdgeS002G008082F04U / q11EdgeS002G008082Y = q11EdgeS002G008082F04AtanArgument := by
  have hBridge1 : q11EdgeS002G008082F04U = N3.frac (34632517373610230769101) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34632517373610230769101 : Int) * 1004621700933846649 * (778406414850000000000 : Int) = (34632517373610230769101 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082F04U / q11EdgeS002G008082Y) = N3.frac (34632517373610230769101) (778406414850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082F04AtanArgument = N3.frac (34632517373610230769101) (778406414850000000000) := rfl
  have hInt10 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34632517373610230769101 : Int) * 778406414850000000000 = (34632517373610230769101 : Int) * 778406414850000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082F04U / q11EdgeS002G008082Y) = q11EdgeS002G008082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082F04LogK : Int := 6
def q11EdgeS002G008082F04LogDown : Rat := ((817075514049 : Rat) / 1099511627776)
def q11EdgeS002G008082F04LogUp : Rat := ((408537757025 : Rat) / 549755813888)
def q11EdgeS002G008082F04LogY : Rat := ((-282436113727 : Rat) / 1916587141825)
theorem q11EdgeS002G008082F04LogK_exact : logRed q11EdgeS002G008082F04LogArgument = q11EdgeS002G008082F04LogK := by
  have hBridge1 : q11EdgeS002G008082F04LogArgument = N3.frac (1200017176180094106854753949774903597976348201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7253912347377942743060314143562676526108199 : Int) * 1200017176180094106854753949774903597976348201 + (344996466307565956401308384372638479470772905 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082F04LogArgument.num = (1200017176180094106854753949774903597976348201 : Int) ∧ q11EdgeS002G008082F04LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (-7253912347377942743060314143562676526108199) (344996466307565956401308384372638479470772905) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1200017176180094106854753949774903597976348201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1200017176180094106854753949774903597976348201 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1200017176180094106854753949774903597976348201 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (807411809589772173589948931078823360800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1200017176180094106854753949774903597976348201 : Int) * 1 * (807411809589772173589948931078823360800000000 : Int) = (1200017176180094106854753949774903597976348201 : Int) * 25231619049680380424685904096213230025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082F04LogArgument / pow2z (5 : Int)) = N3.frac (1200017176180094106854753949774903597976348201) (807411809589772173589948931078823360800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (807411809589772173589948931078823360800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 807411809589772173589948931078823360799999999 rfl
  have hInt41 : (4 : Int) * 807411809589772173589948931078823360800000000 < (1200017176180094106854753949774903597976348201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 370404290181193626204466125009417350729044602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G008082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G008082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1200017176180094106854753949774903597976348201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G008082F04LogArgument (5) he hBridge42
theorem q11EdgeS002G008082F04LogDown_exact : rdn (q11EdgeS002G008082F04LogArgument / pow2z q11EdgeS002G008082F04LogK) = q11EdgeS002G008082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogArgument = N3.frac (1200017176180094106854753949774903597976348201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1614823619179544347179897862157646721600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1200017176180094106854753949774903597976348201 : Int) * 1 * (1614823619179544347179897862157646721600000000 : Int) = (1200017176180094106854753949774903597976348201 : Int) * 25231619049680380424685904096213230025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F04LogArgument / pow2z q11EdgeS002G008082F04LogK) = N3.frac (1200017176180094106854753949774903597976348201) (1614823619179544347179897862157646721600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1614823619179544347179897862157646721600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817075514049 : Int) * 1614823619179544347179897862157646721600000000 ≤ (1200017176180094106854753949774903597976348201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1341432059128225719194264476994118271279230976 rfl
  have hInt18 : (1200017176180094106854753949774903597976348201 : Int) * 1099511627776 < ((817075514049 : Int)+1) * 1614823619179544347179897862157646721600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 273391560051318627985633385163528450320769023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082F04LogArgument / pow2z q11EdgeS002G008082F04LogK)) = N3.frac (817075514049) 1099511627776 := root129_rdn_cert (817075514049 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F04LogDown = N3.frac (817075514049) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817075514049 : Int) * 1099511627776 = (817075514049 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082F04LogArgument / pow2z q11EdgeS002G008082F04LogK)) = q11EdgeS002G008082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F04LogUp_exact : rup (q11EdgeS002G008082F04LogArgument / pow2z q11EdgeS002G008082F04LogK) = q11EdgeS002G008082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS002G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogArgument = N3.frac (1200017176180094106854753949774903597976348201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1614823619179544347179897862157646721600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1200017176180094106854753949774903597976348201 : Int) * 1 * (1614823619179544347179897862157646721600000000 : Int) = (1200017176180094106854753949774903597976348201 : Int) * 25231619049680380424685904096213230025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F04LogArgument / pow2z q11EdgeS002G008082F04LogK) = N3.frac (1200017176180094106854753949774903597976348201) (1614823619179544347179897862157646721600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1614823619179544347179897862157646721600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817075514050 : Int)-1) * 1614823619179544347179897862157646721600000000 < (1200017176180094106854753949774903597976348201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1341432059128225719194264476994118271279230975 rfl
  have hInt18 : (1200017176180094106854753949774903597976348201 : Int) * 1099511627776 ≤ (817075514050 : Int) * 1614823619179544347179897862157646721600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 273391560051318627985633385163528450320769024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082F04LogArgument / pow2z q11EdgeS002G008082F04LogK)) = N3.frac (817075514050) 1099511627776 := root129_rup_cert (817075514050 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F04LogUp = N3.frac (408537757025) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817075514050 : Int) * 549755813888 = (408537757025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082F04LogArgument / pow2z q11EdgeS002G008082F04LogK)) = q11EdgeS002G008082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F04LogY_exact : logCoordinate q11EdgeS002G008082F04LogDown = q11EdgeS002G008082F04LogY := by
  have hBridge1 : q11EdgeS002G008082F04LogDown = N3.frac (817075514049) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817075514049 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-282436113727 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082F04LogDown - (1 : Rat)) = N3.frac (-282436113727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817075514049 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1916587141825 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082F04LogDown + (1 : Rat)) = N3.frac (1916587141825) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-282436113727 : Int) * 1099511627776 * (1916587141825 : Int) = (-282436113727 : Int) * 1099511627776 * (1916587141825 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082F04LogDown - (1 : Rat)) / (q11EdgeS002G008082F04LogDown + (1 : Rat))) = N3.frac (-282436113727) (1916587141825) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082F04LogDown = ((q11EdgeS002G008082F04LogDown - (1 : Rat)) / (q11EdgeS002G008082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082F04LogDown = N3.frac (-282436113727) (1916587141825) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt23 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-282436113727 : Int) * 1916587141825 = (-282436113727 : Int) * 1916587141825 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082F04LogDown = q11EdgeS002G008082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082F04LogH0 : Rat := ((466866441949386124086973264855088756846081332035632259061122129712979625958235464418765214565465130775713408189416875672518012 : Rat) / 463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125)
def q11EdgeS002G008082F04LogH1 : Rat := ((42613857446468782926990572109906428667202908103921637071670487616041329246752679539551813239916757703 : Rat) / 126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125)
def q11EdgeS002G008082F04LogH2 : Rat := ((6978041387958444410475915646660706111722071083313989519540708365542652401632 : Rat) / 34348253205777623923658057486232850626526676691043419976208031695477783203125)
def q11EdgeS002G008082F04LogH3 : Rat := ((1358788161667192347328426536682264988339445622719983 : Rat) / 9350773025828442412424857329945487856321763833203125)
def q11EdgeS002G008082F04LogH4 : Rat := ((41124300419333047208111636 : Rat) / 363657320948683343768731875)
def q11EdgeS002G008082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F04LogP1 : Rat := ((79770158337210877830529 : Rat) / 3673306272208922664330625)
def q11EdgeS002G008082F04LogP2 : Rat := ((6363278161143694121431167234399954617644419841 : Rat) / 13493178969449411850540919668031007007679312890625)
def q11EdgeS002G008082F04LogP3 : Rat := ((507599706458148555369334862016566948266104115929939275377412923125889 : Rat) / 49564578940516051837890414843048846502924497389673044698712888449462890625)
def q11EdgeS002G008082F04LogP4 : Rat := ((40491308956088273250554705055325873350383794141965502209805417414932473658803988725474465281 : Rat) / 182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625)
def q11EdgeS002G008082F04LogP5 : Rat := ((3229998126708086456733609858132973981340824527512652318846078965291504373741568130132460945019059028691643612363649 : Rat) / 668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625)
def q11EdgeS002G008082F04LogP6 : Rat := ((257657461996398580229498293537328391962820625141401445048083867786505353567171808391748767049427770718967277223550415323378199942942040321 : Rat) / 2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625)
theorem q11EdgeS002G008082F04LogH6_exact : hsum (q11EdgeS002G008082F04LogY ^ 2) 6 0 = q11EdgeS002G008082F04LogH6 := by
  have hBridge1 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt2 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge6 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge8 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082F04LogH5_exact : hsum (q11EdgeS002G008082F04LogY ^ 2) 5 1 = q11EdgeS002G008082F04LogH5 := by
  have hBridge1 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt2 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge6 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge8 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79770158337210877830529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3673306272208922664330625 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH6)) = q11EdgeS002G008082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 5 0 q11EdgeS002G008082F04LogH6 q11EdgeS002G008082F04LogH5 q11EdgeS002G008082F04LogH6_exact hBridge32
theorem q11EdgeS002G008082F04LogH4_exact : hsum (q11EdgeS002G008082F04LogY ^ 2) 4 2 = q11EdgeS002G008082F04LogH4 := by
  have hBridge1 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt2 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge6 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge8 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogH4 = N3.frac (41124300419333047208111636) (363657320948683343768731875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40406368994298149307636875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79770158337210877830529 : Int) * (1 : Int) * (40406368994298149307636875 : Int) = (79770158337210877830529 : Int) * 3673306272208922664330625 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH5) = N3.frac (79770158337210877830529) (40406368994298149307636875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40406368994298149307636875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (363657320948683343768731875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40406368994298149307636875 + (79770158337210877830529 : Int) * 9) * (363657320948683343768731875 : Int) = (41124300419333047208111636 : Int) * 9 * 40406368994298149307636875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH5)) = N3.frac (41124300419333047208111636) (363657320948683343768731875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (363657320948683343768731875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (363657320948683343768731875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41124300419333047208111636 : Int) * 363657320948683343768731875 = (41124300419333047208111636 : Int) * 363657320948683343768731875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH5)) = q11EdgeS002G008082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 4 1 q11EdgeS002G008082F04LogH5 q11EdgeS002G008082F04LogH4 q11EdgeS002G008082F04LogH5_exact hBridge32
theorem q11EdgeS002G008082F04LogH3_exact : hsum (q11EdgeS002G008082F04LogY ^ 2) 3 3 = q11EdgeS002G008082F04LogH3 := by
  have hBridge1 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt2 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge6 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge8 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogH3 = N3.frac (1358788161667192347328426536682264988339445622719983) (9350773025828442412424857329945487856321763833203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F04LogH4 = N3.frac (41124300419333047208111636) (363657320948683343768731875) := rfl
  have hInt19 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (363657320948683343768731875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1335824717975491773203551047135069693760251976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79770158337210877830529 : Int) * (41124300419333047208111636 : Int) * (1335824717975491773203551047135069693760251976171875 : Int) = (3280491955957224874982212792456470654170520935444 : Int) * 3673306272208922664330625 * 363657320948683343768731875 := rfl
  have hBridge23 : ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH4) = N3.frac (3280491955957224874982212792456470654170520935444) (1335824717975491773203551047135069693760251976171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1335824717975491773203551047135069693760251976171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9350773025828442412424857329945487856321763833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1335824717975491773203551047135069693760251976171875 + (3280491955957224874982212792456470654170520935444 : Int) * 7) * (9350773025828442412424857329945487856321763833203125 : Int) = (1358788161667192347328426536682264988339445622719983 : Int) * 7 * 1335824717975491773203551047135069693760251976171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH4)) = N3.frac (1358788161667192347328426536682264988339445622719983) (9350773025828442412424857329945487856321763833203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9350773025828442412424857329945487856321763833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9350773025828442412424857329945487856321763833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1358788161667192347328426536682264988339445622719983 : Int) * 9350773025828442412424857329945487856321763833203125 = (1358788161667192347328426536682264988339445622719983 : Int) * 9350773025828442412424857329945487856321763833203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH4)) = q11EdgeS002G008082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 3 2 q11EdgeS002G008082F04LogH4 q11EdgeS002G008082F04LogH3 q11EdgeS002G008082F04LogH4_exact hBridge32
theorem q11EdgeS002G008082F04LogH2_exact : hsum (q11EdgeS002G008082F04LogY ^ 2) 2 4 = q11EdgeS002G008082F04LogH2 := by
  have hBridge1 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt2 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge6 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge8 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogH2 = N3.frac (6978041387958444410475915646660706111722071083313989519540708365542652401632) (34348253205777623923658057486232850626526676691043419976208031695477783203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F04LogH3 = N3.frac (1358788161667192347328426536682264988339445622719983) (9350773025828442412424857329945487856321763833203125) := rfl
  have hInt19 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9350773025828442412424857329945487856321763833203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34348253205777623923658057486232850626526676691043419976208031695477783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79770158337210877830529 : Int) * (1358788161667192347328426536682264988339445622719983 : Int) * (34348253205777623923658057486232850626526676691043419976208031695477783203125 : Int) = (108390746802919625744304149414135986416735745105305524299102026447095761007 : Int) * 3673306272208922664330625 * 9350773025828442412424857329945487856321763833203125 := rfl
  have hBridge23 : ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH3) = N3.frac (108390746802919625744304149414135986416735745105305524299102026447095761007) (34348253205777623923658057486232850626526676691043419976208031695477783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34348253205777623923658057486232850626526676691043419976208031695477783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34348253205777623923658057486232850626526676691043419976208031695477783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34348253205777623923658057486232850626526676691043419976208031695477783203125 + (108390746802919625744304149414135986416735745105305524299102026447095761007 : Int) * 5) * (34348253205777623923658057486232850626526676691043419976208031695477783203125 : Int) = (6978041387958444410475915646660706111722071083313989519540708365542652401632 : Int) * 5 * 34348253205777623923658057486232850626526676691043419976208031695477783203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH3)) = N3.frac (6978041387958444410475915646660706111722071083313989519540708365542652401632) (34348253205777623923658057486232850626526676691043419976208031695477783203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (34348253205777623923658057486232850626526676691043419976208031695477783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34348253205777623923658057486232850626526676691043419976208031695477783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6978041387958444410475915646660706111722071083313989519540708365542652401632 : Int) * 34348253205777623923658057486232850626526676691043419976208031695477783203125 = (6978041387958444410475915646660706111722071083313989519540708365542652401632 : Int) * 34348253205777623923658057486232850626526676691043419976208031695477783203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH3)) = q11EdgeS002G008082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 2 3 q11EdgeS002G008082F04LogH3 q11EdgeS002G008082F04LogH2 q11EdgeS002G008082F04LogH3_exact hBridge32
theorem q11EdgeS002G008082F04LogH1_exact : hsum (q11EdgeS002G008082F04LogY ^ 2) 1 5 = q11EdgeS002G008082F04LogH1 := by
  have hBridge1 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt2 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge6 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge8 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogH1 = N3.frac (42613857446468782926990572109906428667202908103921637071670487616041329246752679539551813239916757703) (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F04LogH2 = N3.frac (6978041387958444410475915646660706111722071083313989519540708365542652401632) (34348253205777623923658057486232850626526676691043419976208031695477783203125) := rfl
  have hInt19 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34348253205777623923658057486232850626526676691043419976208031695477783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79770158337210877830529 : Int) * (6978041387958444410475915646660706111722071083313989519540708365542652401632 : Int) * (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 : Int) = (556639466401055870029110661440867079300265837881717264107176840758074444637763473242256507739023328 : Int) * 3673306272208922664330625 * 34348253205777623923658057486232850626526676691043419976208031695477783203125 := rfl
  have hBridge23 : ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH2) = N3.frac (556639466401055870029110661440867079300265837881717264107176840758074444637763473242256507739023328) (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 + (556639466401055870029110661440867079300265837881717264107176840758074444637763473242256507739023328 : Int) * 3) * (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 : Int) = (42613857446468782926990572109906428667202908103921637071670487616041329246752679539551813239916757703 : Int) * 3 * 126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH2)) = N3.frac (42613857446468782926990572109906428667202908103921637071670487616041329246752679539551813239916757703) (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42613857446468782926990572109906428667202908103921637071670487616041329246752679539551813239916757703 : Int) * 126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 = (42613857446468782926990572109906428667202908103921637071670487616041329246752679539551813239916757703 : Int) * 126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH2)) = q11EdgeS002G008082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 1 4 q11EdgeS002G008082F04LogH2 q11EdgeS002G008082F04LogH1 q11EdgeS002G008082F04LogH2_exact hBridge32
theorem q11EdgeS002G008082F04LogH0_exact : hsum (q11EdgeS002G008082F04LogY ^ 2) 0 6 = q11EdgeS002G008082F04LogH0 := by
  have hBridge1 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt2 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge6 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge8 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F04LogH0 = N3.frac (466866441949386124086973264855088756846081332035632259061122129712979625958235464418765214565465130775713408189416875672518012) (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F04LogH1 = N3.frac (42613857446468782926990572109906428667202908103921637071670487616041329246752679539551813239916757703) (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125) := rfl
  have hInt19 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79770158337210877830529 : Int) * (42613857446468782926990572109906428667202908103921637071670487616041329246752679539551813239916757703 : Int) * (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 : Int) = (3399314155864147633422503656809018787482345460183219482042998561924310468063836546599824998943130983692996244359960389314887 : Int) * 3673306272208922664330625 * 126171653940203181170884384345396684763707926798119759422689932325849764406344748198928670196533203125 := rfl
  have hBridge23 : ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH1) = N3.frac (3399314155864147633422503656809018787482345460183219482042998561924310468063836546599824998943130983692996244359960389314887) (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 + (3399314155864147633422503656809018787482345460183219482042998561924310468063836546599824998943130983692996244359960389314887 : Int) * 1) * (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 : Int) = (466866441949386124086973264855088756846081332035632259061122129712979625958235464418765214565465130775713408189416875672518012 : Int) * 1 * 463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH1)) = N3.frac (466866441949386124086973264855088756846081332035632259061122129712979625958235464418765214565465130775713408189416875672518012) (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (466866441949386124086973264855088756846081332035632259061122129712979625958235464418765214565465130775713408189416875672518012 : Int) * 463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 = (466866441949386124086973264855088756846081332035632259061122129712979625958235464418765214565465130775713408189416875672518012 : Int) * 463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F04LogY ^ 2) * q11EdgeS002G008082F04LogH1)) = q11EdgeS002G008082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 0 5 q11EdgeS002G008082F04LogH1 q11EdgeS002G008082F04LogH0 q11EdgeS002G008082F04LogH1_exact hBridge32
theorem q11EdgeS002G008082F04LogP0_exact : (q11EdgeS002G008082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F04LogP0 := by
  have hBridge1 : q11EdgeS002G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082F04LogP1_exact : (q11EdgeS002G008082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F04LogP1 := by
  have hBridge1 : q11EdgeS002G008082F04LogP1 = N3.frac (79770158337210877830529) (3673306272208922664330625) := rfl
  have hBridge2 : q11EdgeS002G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt4 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge8 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge10 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79770158337210877830529 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1 * 3673306272208922664330625 := rfl
  have hBridge15 : (q11EdgeS002G008082F04LogP0 * (q11EdgeS002G008082F04LogY ^ 2)) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79770158337210877830529 : Int) * 3673306272208922664330625 = (79770158337210877830529 : Int) * 3673306272208922664330625 := rfl
  have hBridge19 : (q11EdgeS002G008082F04LogP0 * (q11EdgeS002G008082F04LogY ^ 2)) = q11EdgeS002G008082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 0 q11EdgeS002G008082F04LogP0 q11EdgeS002G008082F04LogP1 q11EdgeS002G008082F04LogP0_exact hBridge19
theorem q11EdgeS002G008082F04LogP2_exact : (q11EdgeS002G008082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F04LogP2 := by
  have hBridge1 : q11EdgeS002G008082F04LogP2 = N3.frac (6363278161143694121431167234399954617644419841) (13493178969449411850540919668031007007679312890625) := rfl
  have hBridge2 : q11EdgeS002G008082F04LogP1 = N3.frac (79770158337210877830529) (3673306272208922664330625) := rfl
  have hBridge3 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt4 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge8 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge10 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge9.trans hBridge8
  have hInt11 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13493178969449411850540919668031007007679312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79770158337210877830529 : Int) * (79770158337210877830529 : Int) * (13493178969449411850540919668031007007679312890625 : Int) = (6363278161143694121431167234399954617644419841 : Int) * 3673306272208922664330625 * 3673306272208922664330625 := rfl
  have hBridge15 : (q11EdgeS002G008082F04LogP1 * (q11EdgeS002G008082F04LogY ^ 2)) = N3.frac (6363278161143694121431167234399954617644419841) (13493178969449411850540919668031007007679312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13493178969449411850540919668031007007679312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13493178969449411850540919668031007007679312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6363278161143694121431167234399954617644419841 : Int) * 13493178969449411850540919668031007007679312890625 = (6363278161143694121431167234399954617644419841 : Int) * 13493178969449411850540919668031007007679312890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F04LogP1 * (q11EdgeS002G008082F04LogY ^ 2)) = q11EdgeS002G008082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 1 q11EdgeS002G008082F04LogP1 q11EdgeS002G008082F04LogP2 q11EdgeS002G008082F04LogP1_exact hBridge19
theorem q11EdgeS002G008082F04LogP3_exact : (q11EdgeS002G008082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F04LogP3 := by
  have hBridge1 : q11EdgeS002G008082F04LogP3 = N3.frac (507599706458148555369334862016566948266104115929939275377412923125889) (49564578940516051837890414843048846502924497389673044698712888449462890625) := rfl
  have hBridge2 : q11EdgeS002G008082F04LogP2 = N3.frac (6363278161143694121431167234399954617644419841) (13493178969449411850540919668031007007679312890625) := rfl
  have hBridge3 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt4 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge8 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge10 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge9.trans hBridge8
  have hInt11 : (13493178969449411850540919668031007007679312890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49564578940516051837890414843048846502924497389673044698712888449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6363278161143694121431167234399954617644419841 : Int) * (79770158337210877830529 : Int) * (49564578940516051837890414843048846502924497389673044698712888449462890625 : Int) = (507599706458148555369334862016566948266104115929939275377412923125889 : Int) * 13493178969449411850540919668031007007679312890625 * 3673306272208922664330625 := rfl
  have hBridge15 : (q11EdgeS002G008082F04LogP2 * (q11EdgeS002G008082F04LogY ^ 2)) = N3.frac (507599706458148555369334862016566948266104115929939275377412923125889) (49564578940516051837890414843048846502924497389673044698712888449462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49564578940516051837890414843048846502924497389673044698712888449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49564578940516051837890414843048846502924497389673044698712888449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (507599706458148555369334862016566948266104115929939275377412923125889 : Int) * 49564578940516051837890414843048846502924497389673044698712888449462890625 = (507599706458148555369334862016566948266104115929939275377412923125889 : Int) * 49564578940516051837890414843048846502924497389673044698712888449462890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F04LogP2 * (q11EdgeS002G008082F04LogY ^ 2)) = q11EdgeS002G008082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 2 q11EdgeS002G008082F04LogP2 q11EdgeS002G008082F04LogP3 q11EdgeS002G008082F04LogP2_exact hBridge19
theorem q11EdgeS002G008082F04LogP4_exact : (q11EdgeS002G008082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F04LogP4 := by
  have hBridge1 : q11EdgeS002G008082F04LogP4 = N3.frac (40491308956088273250554705055325873350383794141965502209805417414932473658803988725474465281) (182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625) := rfl
  have hBridge2 : q11EdgeS002G008082F04LogP3 = N3.frac (507599706458148555369334862016566948266104115929939275377412923125889) (49564578940516051837890414843048846502924497389673044698712888449462890625) := rfl
  have hBridge3 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt4 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge8 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge10 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge9.trans hBridge8
  have hInt11 : (49564578940516051837890414843048846502924497389673044698712888449462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (507599706458148555369334862016566948266104115929939275377412923125889 : Int) * (79770158337210877830529 : Int) * (182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625 : Int) = (40491308956088273250554705055325873350383794141965502209805417414932473658803988725474465281 : Int) * 49564578940516051837890414843048846502924497389673044698712888449462890625 * 3673306272208922664330625 := rfl
  have hBridge15 : (q11EdgeS002G008082F04LogP3 * (q11EdgeS002G008082F04LogY ^ 2)) = N3.frac (40491308956088273250554705055325873350383794141965502209805417414932473658803988725474465281) (182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40491308956088273250554705055325873350383794141965502209805417414932473658803988725474465281 : Int) * 182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625 = (40491308956088273250554705055325873350383794141965502209805417414932473658803988725474465281 : Int) * 182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F04LogP3 * (q11EdgeS002G008082F04LogY ^ 2)) = q11EdgeS002G008082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 3 q11EdgeS002G008082F04LogP3 q11EdgeS002G008082F04LogP4 q11EdgeS002G008082F04LogP3_exact hBridge19
theorem q11EdgeS002G008082F04LogP5_exact : (q11EdgeS002G008082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F04LogP5 := by
  have hBridge1 : q11EdgeS002G008082F04LogP5 = N3.frac (3229998126708086456733609858132973981340824527512652318846078965291504373741568130132460945019059028691643612363649) (668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625) := rfl
  have hBridge2 : q11EdgeS002G008082F04LogP4 = N3.frac (40491308956088273250554705055325873350383794141965502209805417414932473658803988725474465281) (182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625) := rfl
  have hBridge3 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt4 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge8 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge10 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge9.trans hBridge8
  have hInt11 : (182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40491308956088273250554705055325873350383794141965502209805417414932473658803988725474465281 : Int) * (79770158337210877830529 : Int) * (668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625 : Int) = (3229998126708086456733609858132973981340824527512652318846078965291504373741568130132460945019059028691643612363649 : Int) * 182065878701591892021478188088595504709535247904934717781659354005555215593571065222119293212890625 * 3673306272208922664330625 := rfl
  have hBridge15 : (q11EdgeS002G008082F04LogP4 * (q11EdgeS002G008082F04LogY ^ 2)) = N3.frac (3229998126708086456733609858132973981340824527512652318846078965291504373741568130132460945019059028691643612363649) (668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3229998126708086456733609858132973981340824527512652318846078965291504373741568130132460945019059028691643612363649 : Int) * 668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625 = (3229998126708086456733609858132973981340824527512652318846078965291504373741568130132460945019059028691643612363649 : Int) * 668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F04LogP4 * (q11EdgeS002G008082F04LogY ^ 2)) = q11EdgeS002G008082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 4 q11EdgeS002G008082F04LogP4 q11EdgeS002G008082F04LogP5 q11EdgeS002G008082F04LogP4_exact hBridge19
theorem q11EdgeS002G008082F04LogP6_exact : (q11EdgeS002G008082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F04LogP6 := by
  have hBridge1 : q11EdgeS002G008082F04LogP6 = N3.frac (257657461996398580229498293537328391962820625141401445048083867786505353567171808391748767049427770718967277223550415323378199942942040321) (2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625) := rfl
  have hBridge2 : q11EdgeS002G008082F04LogP5 = N3.frac (3229998126708086456733609858132973981340824527512652318846078965291504373741568130132460945019059028691643612363649) (668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625) := rfl
  have hBridge3 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hInt4 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge8 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge10 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge9.trans hBridge8
  have hInt11 : (668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3229998126708086456733609858132973981340824527512652318846078965291504373741568130132460945019059028691643612363649 : Int) * (79770158337210877830529 : Int) * (2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625 : Int) = (257657461996398580229498293537328391962820625141401445048083867786505353567171808391748767049427770718967277223550415323378199942942040321 : Int) * 668783734189786401808875557284674946693505031133404097516708702959675779928097587117121774266265511965397419834136962890625 * 3673306272208922664330625 := rfl
  have hBridge15 : (q11EdgeS002G008082F04LogP5 * (q11EdgeS002G008082F04LogY ^ 2)) = N3.frac (257657461996398580229498293537328391962820625141401445048083867786505353567171808391748767049427770718967277223550415323378199942942040321) (2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (257657461996398580229498293537328391962820625141401445048083867786505353567171808391748767049427770718967277223550415323378199942942040321 : Int) * 2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625 = (257657461996398580229498293537328391962820625141401445048083867786505353567171808391748767049427770718967277223550415323378199942942040321 : Int) * 2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625 := rfl
  have hBridge19 : (q11EdgeS002G008082F04LogP5 * (q11EdgeS002G008082F04LogY ^ 2)) = q11EdgeS002G008082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04LogY ^ 2) 5 q11EdgeS002G008082F04LogP5 q11EdgeS002G008082F04LogP6 q11EdgeS002G008082F04LogP5_exact hBridge19
def q11EdgeS002G008082F04LogPositive : QI := ⟨((265394153025 : Rat) / 68719476736), ((530788306059 : Rat) / 137438953472)⟩
theorem q11EdgeS002G008082F04LogPositive_exact : logPos q11EdgeS002G008082F04LogArgument q11EdgeS002G008082F04LogK = q11EdgeS002G008082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082F04LogArgument q11EdgeS002G008082F04LogK q11EdgeS002G008082F04LogDown q11EdgeS002G008082F04LogUp q11EdgeS002G008082F04LogY q11EdgeS002G008082F04LogH0 q11EdgeS002G008082F04LogP6 q11EdgeS002G008082F04LogPositive
    q11EdgeS002G008082F04LogDown_exact q11EdgeS002G008082F04LogUp_exact q11EdgeS002G008082F04LogY_exact q11EdgeS002G008082F04LogH0_exact q11EdgeS002G008082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F04LogDown = N3.frac (817075514049) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082F04LogUp = N3.frac (408537757025) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082F04LogY = N3.frac (-282436113727) (1916587141825) := rfl
  have hBridge7 : q11EdgeS002G008082F04LogH0 = N3.frac (466866441949386124086973264855088756846081332035632259061122129712979625958235464418765214565465130775713408189416875672518012) (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125) := rfl
  have hBridge8 : q11EdgeS002G008082F04LogP6 = N3.frac (257657461996398580229498293537328391962820625141401445048083867786505353567171808391748767049427770718967277223550415323378199942942040321) (2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817075514049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817075514048 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1916587141825 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1916587141824 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-282436113727 : Int) * 1 < (0 : Int) * 1916587141825 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282436113726 rfl
  have hBridge16 : q11EdgeS002G008082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082F04LogY) = N3.frac (282436113727) (1916587141825) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-282436113727) (1916587141825))
  have hInt18 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-282436113727 : Int) * (466866441949386124086973264855088756846081332035632259061122129712979625958235464418765214565465130775713408189416875672518012 : Int) * (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 : Int) = (-131859943493736662920464115071820340303258876929107481136537016071851559505174112980823034093923266562422319884944917855256316845687950724 : Int) * 1916587141825 * 463467127793521976453550761198279738058598986575449039579079131151055315490171627872165389566521999792020411945056915283203125 := rfl
  have hBridge22 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0) = N3.frac (-131859943493736662920464115071820340303258876929107481136537016071851559505174112980823034093923266562422319884944917855256316845687950724) (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-131859943493736662920464115071820340303258876929107481136537016071851559505174112980823034093923266562422319884944917855256316845687950724 : Int) * (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 : Int) = (-263719886987473325840928230143640680606517753858214962273074032143703119010348225961646068187846533124844639769889835710512633691375901448 : Int) * 1 * 888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) = N3.frac (-263719886987473325840928230143640680606517753858214962273074032143703119010348225961646068187846533124844639769889835710512633691375901448) (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4708378982803088109767847998912094725403252924586961752926075028296946563982532329061412587025694576930375265883466264782092828301778088316072523593902587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (282436113727 : Int) * (257657461996398580229498293537328391962820625141401445048083867786505353567171808391748767049427770718967277223550415323378199942942040321 : Int) * (4708378982803088109767847998912094725403252924586961752926075028296946563982532329061412587025694576930375265883466264782092828301778088316072523593902587890625 : Int) = (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367 : Int) * 1916587141825 * 2456647485550647307712769408614674600540976069890399256970959527738950301972154539220288493091249728952498611957271245157197916860640048980712890625 := rfl
  have hBridge32 : ((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) = N3.frac (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367) (4708378982803088109767847998912094725403252924586961752926075028296946563982532329061412587025694576930375265883466264782092828301778088316072523593902587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1916587141825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-282436113727 : Int) * (-282436113727 : Int) * (3673306272208922664330625 : Int) = (79770158337210877830529 : Int) * 1916587141825 * 1916587141825 := rfl
  have hBridge37 : (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) = N3.frac (79770158337210877830529) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082F04LogY ^ 2) = (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogY) := pow_two q11EdgeS002G008082F04LogY
  have hBridge39 : (q11EdgeS002G008082F04LogY ^ 2) = N3.frac (79770158337210877830529) (3673306272208922664330625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3673306272208922664330625 - (79770158337210877830529 : Int) * 1) * (3673306272208922664330625 : Int) = (3593536113871711786500096 : Int) * 1 * 3673306272208922664330625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2)) = N3.frac (3593536113871711786500096) (3673306272208922664330625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4708378982803088109767847998912094725403252924586961752926075028296946563982532329061412587025694576930375265883466264782092828301778088316072523593902587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3673306272208922664330625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4606131005330754893040634802702294181126430220585327340996793074103237994951781321980228300735979884871205746585066538395506119384215060480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3593536113871711786500096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367 : Int) * 3673306272208922664330625 * (4606131005330754893040634802702294181126430220585327340996793074103237994951781321980228300735979884871205746585066538395506119384215060480000000000000000000000 : Int) = (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367 : Int) * 4708378982803088109767847998912094725403252924586961752926075028296946563982532329061412587025694576930375265883466264782092828301778088316072523593902587890625 * (3593536113871711786500096 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))) = N3.frac (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367) (4606131005330754893040634802702294181126430220585327340996793074103237994951781321980228300735979884871205746585066538395506119384215060480000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4606131005330754893040634802702294181126430220585327340996793074103237994951781321980228300735979884871205746585066538395506119384215060480000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367 : Int) * (2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000 : Int) = (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367 : Int) * 1 * 4606131005330754893040634802702294181126430220585327340996793074103237994951781321980228300735979884871205746585066538395506119384215060480000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2)))) = N3.frac (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367) (2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS002G008082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS002G008082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G008082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((408537757025 : Int) * 1099511627776 - (817075514049 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G008082F04LogUp - q11EdgeS002G008082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817075514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817075514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817075514049 : Int) = (1 : Int) * 1099511627776 * (817075514049 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082F04LogUp - q11EdgeS002G008082F04LogDown) / q11EdgeS002G008082F04LogDown) = N3.frac (1) (817075514049) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-263719886987473325840928230143640680606517753858214962273074032143703119010348225961646068187846533124844639769889835710512633691375901448 : Int) * 2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000 - (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367 : Int) * 888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125) * (106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 : Int) = (-31589564597883786172611138174712570777650392229806258864664451948973099931388197630304096138702497347411856849085073577701474838461290291470199574148777183374789 : Int) * 888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 * 2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) = N3.frac (-31589564597883786172611138174712570777650392229806258864664451948973099931388197630304096138702497347411856849085073577701474838461290291470199574148777183374789) (106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-31589564597883786172611138174712570777650392229806258864664451948973099931388197630304096138702497347411856849085073577701474838461290291470199574148777183374789 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000) * (106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 : Int) = (410922358743493835118908208523598264004725694038094136860343023869000628313037237581125556891060202288137493780827183669396265788974816861594563252386915456291387 : Int) * 106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) + ((q11EdgeS002G008082F04LogK : Rat) * L2.lo)) = N3.frac (410922358743493835118908208523598264004725694038094136860343023869000628313037237581125556891060202288137493780827183669396265788974816861594563252386915456291387) (106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-263719886987473325840928230143640680606517753858214962273074032143703119010348225961646068187846533124844639769889835710512633691375901448 : Int) * 2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000 + (72771772239025009870119913793661310832157238838138093989762756265583457795992082008680207738784212081054322465902221904991728760917323011071375586367 : Int) * 888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125) * (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Int) = (-157947822955798372088626136313567453715580435544574649980102460321595106262241430649772138805502230761740978263978270909260547672200272769807194639628910395972391 : Int) * 888275137787628303601435803277564075272539906044481419482808573038305429447781689142220970462988075287371645771835722199585437774658203125 * 2303065502665377446520317401351147090563215110292663670498396537051618997475890660990114150367989942435602873292533269197753059692107530240000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) = N3.frac (-157947822955798372088626136313567453715580435544574649980102460321595106262241430649772138805502230761740978263978270909260547672200272769807194639628910395972391) (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817075514049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-157947822955798372088626136313567453715580435544574649980102460321595106262241430649772138805502230761740978263978270909260547672200272769807194639628910395972391 : Int) * 817075514049 + (1 : Int) * 532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000) * (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Int) = (-157947822955147259526851585724575944246785448483012616284816536410263552972781727323950279358954863958806549973964874084447708230326052287247194639628910395972391 : Int) * 532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 * 817075514049 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) + ((q11EdgeS002G008082F04LogUp - q11EdgeS002G008082F04LogDown) / q11EdgeS002G008082F04LogDown)) = N3.frac (-157947822955147259526851585724575944246785448483012616284816536410263552972781727323950279358954863958806549973964874084447708230326052287247194639628910395972391) (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-157947822955147259526851585724575944246785448483012616284816536410263552972781727323950279358954863958806549973964874084447708230326052287247194639628910395972391 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000) * (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Int) = (2054611793751740846933937196553672442805972142774762052207741458822470720096656226333551529720360218675072501388006446211256740489237934589184705233782813839271129 : Int) * 532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) + ((q11EdgeS002G008082F04LogUp - q11EdgeS002G008082F04LogDown) / q11EdgeS002G008082F04LogDown)) + ((q11EdgeS002G008082F04LogK : Rat) * L2.hi)) = N3.frac (2054611793751740846933937196553672442805972142774762052207741458822470720096656226333551529720360218675072501388006446211256740489237934589184705233782813839271129) (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4246306448400 : Int) * 106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 ≤ (410922358743493835118908208523598264004725694038094136860343023869000628313037237581125556891060202288137493780827183669396265788974816861594563252386915456291387 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44553398654992428398232495652601495147284039498842715946511826782341892266307815906745761650083505965643477940634490953745621676207958324530130710636700538765312 rfl
  have hInt115 : (410922358743493835118908208523598264004725694038094136860343023869000628313037237581125556891060202288137493780827183669396265788974816861594563252386915456291387 : Int) * 1099511627776 < ((4246306448400 : Int)+1) * 106401626223140438029238663942422995584020538095521061577025920011784797683386148537743273747001135340524852746115037036936191357775367897088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61848227568148009631006168289821500436736498596678345630514093229442905417078332630997512096917629374881374805480546083190569681567409572557869289363299461234687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) + ((q11EdgeS002G008082F04LogK : Rat) * L2.lo))) = N3.frac (4246306448400) 1099511627776 := root129_rdn_cert (4246306448400 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4246306448472 : Int)-1) * 532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 < (2054611793751740846933937196553672442805972142774762052207741458822470720096656226333551529720360218675072501388006446211256740489237934589184705233782813839271129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132290825043658012346056896392853638817315667404941838689504075129839877789165557022488151359816708613015221714156852572179237476823581557048270470579080191279103 rfl
  have hInt119 : (2054611793751740846933937196553672442805972142774762052207741458822470720096656226333551529720360218675072501388006446211256740489237934589184705233782813839271129 : Int) * 1099511627776 ≤ (4246306448472 : Int) * 532008131115702190146193319712114977920102690477605307885129600058923988416930742688716368735005676702624263730575185184680956788876839485440000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399717306072044177800136423319261339102787023072663469195625524929084110627765185666228217375188968089609042016418332612501719312053257928391729529420919808720896 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) + ((q11EdgeS002G008082F04LogUp - q11EdgeS002G008082F04LogDown) / q11EdgeS002G008082F04LogDown)) + ((q11EdgeS002G008082F04LogK : Rat) * L2.hi))) = N3.frac (4246306448472) 1099511627776 := root129_rup_cert (4246306448472 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082F04LogPositive.lo = N3.frac (265394153025) (68719476736) := rfl
  have hBridge122 : q11EdgeS002G008082F04LogPositive.hi = N3.frac (530788306059) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4246306448400 : Int) * 68719476736 = (265394153025 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) + ((q11EdgeS002G008082F04LogK : Rat) * L2.lo))) = q11EdgeS002G008082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4246306448472 : Int) * 137438953472 = (530788306059 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082F04LogY * q11EdgeS002G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F04LogY) * q11EdgeS002G008082F04LogP6) / ((1 : Rat) - (q11EdgeS002G008082F04LogY ^ 2))))) + ((q11EdgeS002G008082F04LogUp - q11EdgeS002G008082F04LogDown) / q11EdgeS002G008082F04LogDown)) + ((q11EdgeS002G008082F04LogK : Rat) * L2.hi))) = q11EdgeS002G008082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082F04LogValue : QI := ⟨((265394153025 : Rat) / 68719476736), ((530788306059 : Rat) / 137438953472)⟩
theorem q11EdgeS002G008082F04LogValue_exact : logI q11EdgeS002G008082F04LogArgument = q11EdgeS002G008082F04LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082F04LogArgument q11EdgeS002G008082F04LogK q11EdgeS002G008082F04LogPositive q11EdgeS002G008082F04LogValue q11EdgeS002G008082F04LogK_exact q11EdgeS002G008082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F04LogArgument = N3.frac (1200017176180094106854753949774903597976348201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (1200017176180094106854753949774903597976348201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1200017176180094106854753949774903597976348200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F04LogPositive.lo = N3.frac (265394153025) (68719476736) := rfl
  have hBridge10 : q11EdgeS002G008082F04LogPositive.hi = N3.frac (530788306059) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G008082F04LogValue.lo = N3.frac (265394153025) (68719476736) := rfl
  have hBridge12 : q11EdgeS002G008082F04LogValue.hi = N3.frac (530788306059) (137438953472) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (265394153025 : Int) * 68719476736 = (265394153025 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS002G008082F04LogPositive.lo = q11EdgeS002G008082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (530788306059 : Int) * 137438953472 = (530788306059 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G008082F04LogPositive.hi = q11EdgeS002G008082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082F04AtanMagnitude : Rat := ((34632517373610230769101 : Rat) / 778406414850000000000)
def q11EdgeS002G008082F04AtanReduced : Rat := ((778406414850000000000 : Rat) / 34632517373610230769101)
def q11EdgeS002G008082F04AtanRatio : Rat := ((778406414850000000000 : Rat) / 34632517373610230769101)
def q11EdgeS002G008082F04AtanDown : Rat := ((772275387 : Rat) / 34359738368)
def q11EdgeS002G008082F04AtanUp : Rat := ((24712812385 : Rat) / 1099511627776)
def q11EdgeS002G008082F04AtanIndex : Nat := 0
theorem q11EdgeS002G008082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082F04AtanArgument = q11EdgeS002G008082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082F04AtanArgument = N3.frac (34632517373610230769101) (778406414850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (0 : Int) * 778406414850000000000 ≤ (34632517373610230769101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34632517373610230769101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082F04AtanMagnitude = N3.frac (34632517373610230769101) (778406414850000000000) := rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34632517373610230769101 : Int) * 778406414850000000000 = (34632517373610230769101 : Int) * 778406414850000000000 := rfl
  have hBridge11 : q11EdgeS002G008082F04AtanArgument = q11EdgeS002G008082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082F04AtanMagnitude = q11EdgeS002G008082F04AtanReduced := by
  have hBridge1 : q11EdgeS002G008082F04AtanMagnitude = N3.frac (34632517373610230769101) (778406414850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (1 : Int) * 778406414850000000000 < (34632517373610230769101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33854110958760230769100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 778406414850000000000 * (34632517373610230769101 : Int) = (778406414850000000000 : Int) * 1 * (34632517373610230769101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082F04AtanMagnitude) = N3.frac (778406414850000000000) (34632517373610230769101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082F04AtanReduced = N3.frac (778406414850000000000) (34632517373610230769101) := rfl
  have hInt14 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (778406414850000000000 : Int) * 34632517373610230769101 = (778406414850000000000 : Int) * 34632517373610230769101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082F04AtanMagnitude) = q11EdgeS002G008082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082F04AtanIndex_exact : atIdx q11EdgeS002G008082F04AtanReduced = q11EdgeS002G008082F04AtanIndex := by
  have hBridge1 : q11EdgeS002G008082F04AtanReduced = N3.frac (778406414850000000000) (34632517373610230769101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34632517373610230769101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34632517373610230769100 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (778406414850000000000 : Int) * 8 < (1 : Int) * 34632517373610230769101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28405266054810230769100 rfl
  have hBridge13 : q11EdgeS002G008082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082F04AtanIndex]
theorem q11EdgeS002G008082F04AtanRatio_exact : (q11EdgeS002G008082F04AtanReduced - (q11EdgeS002G008082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082F04AtanReduced * ((q11EdgeS002G008082F04AtanIndex : Rat) / 4)) = q11EdgeS002G008082F04AtanRatio := by
  have hBridge1 : q11EdgeS002G008082F04AtanReduced = N3.frac (778406414850000000000) (34632517373610230769101) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((778406414850000000000 : Int) * 1 - (0 : Int) * 34632517373610230769101) * (34632517373610230769101 : Int) = (778406414850000000000 : Int) * 34632517373610230769101 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082F04AtanReduced - ((q11EdgeS002G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (778406414850000000000) (34632517373610230769101) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778406414850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34632517373610230769101 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082F04AtanReduced * ((q11EdgeS002G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082F04AtanReduced * ((q11EdgeS002G008082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (778406414850000000000 : Int) * 1 * (34632517373610230769101 : Int) = (778406414850000000000 : Int) * 34632517373610230769101 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F04AtanReduced - ((q11EdgeS002G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F04AtanReduced * ((q11EdgeS002G008082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (778406414850000000000) (34632517373610230769101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082F04AtanRatio = N3.frac (778406414850000000000) (34632517373610230769101) := rfl
  have hInt35 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34632517373610230769101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (778406414850000000000 : Int) * 34632517373610230769101 = (778406414850000000000 : Int) * 34632517373610230769101 := rfl
  have hBridge38 : ((q11EdgeS002G008082F04AtanReduced - ((q11EdgeS002G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F04AtanReduced * ((q11EdgeS002G008082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082F04AtanDown_exact : rdn q11EdgeS002G008082F04AtanRatio = q11EdgeS002G008082F04AtanDown := by
  have hBridge1 : q11EdgeS002G008082F04AtanRatio = N3.frac (778406414850000000000) (34632517373610230769101) := rfl
  have hInt2 : 0 < (34632517373610230769101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (24712812384 : Int) * 34632517373610230769101 ≤ (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23353773133862962653216 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 < ((24712812384 : Int)+1) * 34632517373610230769101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11278744239747268115884 rfl
  have hBridge5 : (rdn q11EdgeS002G008082F04AtanRatio) = N3.frac (24712812384) 1099511627776 := root129_rdn_cert (24712812384 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24712812384 : Int) * 34359738368 = (772275387 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082F04AtanRatio) = q11EdgeS002G008082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082F04AtanUp_exact : rup q11EdgeS002G008082F04AtanRatio = q11EdgeS002G008082F04AtanUp := by
  have hBridge1 : q11EdgeS002G008082F04AtanRatio = N3.frac (778406414850000000000) (34632517373610230769101) := rfl
  have hInt2 : 0 < (34632517373610230769101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((24712812385 : Int)-1) * 34632517373610230769101 < (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23353773133862962653215 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 ≤ (24712812385 : Int) * 34632517373610230769101 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11278744239747268115885 rfl
  have hBridge5 : (rup q11EdgeS002G008082F04AtanRatio) = N3.frac (24712812385) 1099511627776 := root129_rup_cert (24712812385 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F04AtanUp = N3.frac (24712812385) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24712812385 : Int) * 1099511627776 = (24712812385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082F04AtanRatio) = q11EdgeS002G008082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082F04AtanH0 : Rat := ((882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613 : Rat) / (385 * 2 ^ 350))
def q11EdgeS002G008082F04AtanH1 : Rat := ((747700903223351315957855345479044807397684718332509563936315640531434432571043963435849 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS002G008082F04AtanH2 : Rat := ((126658148844323209397024758202701847926893600357553565277317237573 : Rat) / (385 * 2 ^ 210))
def q11EdgeS002G008082F04AtanH3 : Rat := ((15325740712153468179177197328218749079068695 : Rat) / (77 * 2 ^ 140))
def q11EdgeS002G008082F04AtanH4 : Rat := ((12981140144431230339743 : Rat) / (99 * 2 ^ 70))
def q11EdgeS002G008082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F04AtanP1 : Rat := ((596409273365999769 : Rat) / (1 * 2 ^ 70))
def q11EdgeS002G008082F04AtanP2 : Rat := ((355704021356959841428871704908053361 : Rat) / (1 * 2 ^ 140))
def q11EdgeS002G008082F04AtanP3 : Rat := ((212145176910868482165807023239726310806200249365673609 : Rat) / (1 * 2 ^ 210))
def q11EdgeS002G008082F04AtanP4 : Rat := ((126525350809512542990964430250765263951215395994891603334555194423396321 : Rat) / (1 * 2 ^ 280))
def q11EdgeS002G008082F04AtanP5 : Rat := ((75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849 : Rat) / (1 * 2 ^ 350))
def q11EdgeS002G008082F04AtanP6 : Rat := ((45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS002G008082F04AtanH6_exact : hsum (-q11EdgeS002G008082F04AtanDown ^ 2) 6 0 = q11EdgeS002G008082F04AtanH6 := by
  have hBridge1 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge8 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (-596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082F04AtanH5_exact : hsum (-q11EdgeS002G008082F04AtanDown ^ 2) 5 1 = q11EdgeS002G008082F04AtanH5 := by
  have hBridge1 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge8 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (-596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-596409273365999769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH6)) = q11EdgeS002G008082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F04AtanDown ^ 2) 5 0 q11EdgeS002G008082F04AtanH6 q11EdgeS002G008082F04AtanH5 q11EdgeS002G008082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6ba0077d52596f91 : q11EdgeS002G008082F04AtanH4 = N3.frac (12981140144431230339743) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanH4_exact : hsum (-q11EdgeS002G008082F04AtanDown ^ 2) 4 2 = q11EdgeS002G008082F04AtanH4 := by
  have hBridge1 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge8 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (-596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F04AtanH4 = N3.frac (12981140144431230339743) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_6ba0077d52596f91
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-596409273365999769 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-596409273365999769 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH5) = N3.frac (-596409273365999769) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-596409273365999769 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12981140144431230339743 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH5)) = N3.frac (12981140144431230339743) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12981140144431230339743 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12981140144431230339743 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH5)) = q11EdgeS002G008082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F04AtanDown ^ 2) 4 1 q11EdgeS002G008082F04AtanH5 q11EdgeS002G008082F04AtanH4 q11EdgeS002G008082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0e598ff56d35d259 : q11EdgeS002G008082F04AtanH3 = N3.frac (15325740712153468179177197328218749079068695) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanH3_exact : hsum (-q11EdgeS002G008082F04AtanDown ^ 2) 3 3 = q11EdgeS002G008082F04AtanH3 := by
  have hBridge1 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge8 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (-596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F04AtanH3 = N3.frac (15325740712153468179177197328218749079068695) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0e598ff56d35d259
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F04AtanH4 = N3.frac (12981140144431230339743) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_6ba0077d52596f91
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-596409273365999769 : Int) * (12981140144431230339743 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-860230262333604375515569175285636613263 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH4) = N3.frac (-860230262333604375515569175285636613263) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-860230262333604375515569175285636613263 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15325740712153468179177197328218749079068695 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH4)) = N3.frac (15325740712153468179177197328218749079068695) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15325740712153468179177197328218749079068695 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15325740712153468179177197328218749079068695 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH4)) = q11EdgeS002G008082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F04AtanDown ^ 2) 3 2 q11EdgeS002G008082F04AtanH4 q11EdgeS002G008082F04AtanH3 q11EdgeS002G008082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_898dbc046ddc9295 : q11EdgeS002G008082F04AtanH2 = N3.frac (126658148844323209397024758202701847926893600357553565277317237573) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanH2_exact : hsum (-q11EdgeS002G008082F04AtanDown ^ 2) 2 4 = q11EdgeS002G008082F04AtanH2 := by
  have hBridge1 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge8 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (-596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F04AtanH2 = N3.frac (126658148844323209397024758202701847926893600357553565277317237573) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_898dbc046ddc9295
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F04AtanH3 = N3.frac (15325740712153468179177197328218749079068695) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_0e598ff56d35d259
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-596409273365999769 : Int) * (15325740712153468179177197328218749079068695 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-9140413881931169781573770842828191355412259246416840105131455 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH3) = N3.frac (-9140413881931169781573770842828191355412259246416840105131455) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-9140413881931169781573770842828191355412259246416840105131455 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126658148844323209397024758202701847926893600357553565277317237573 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH3)) = N3.frac (126658148844323209397024758202701847926893600357553565277317237573) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126658148844323209397024758202701847926893600357553565277317237573 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126658148844323209397024758202701847926893600357553565277317237573 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH3)) = q11EdgeS002G008082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F04AtanDown ^ 2) 2 3 q11EdgeS002G008082F04AtanH3 q11EdgeS002G008082F04AtanH2 q11EdgeS002G008082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a10b572f9c519417 : q11EdgeS002G008082F04AtanH1 = N3.frac (747700903223351315957855345479044807397684718332509563936315640531434432571043963435849) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanH1_exact : hsum (-q11EdgeS002G008082F04AtanDown ^ 2) 1 5 = q11EdgeS002G008082F04AtanH1 := by
  have hBridge1 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge8 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (-596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F04AtanH1 = N3.frac (747700903223351315957855345479044807397684718332509563936315640531434432571043963435849) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a10b572f9c519417
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F04AtanH2 = N3.frac (126658148844323209397024758202701847926893600357553565277317237573) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_898dbc046ddc9295
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-596409273365999769 : Int) * (126658148844323209397024758202701847926893600357553565277317237573 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-75540094518125448712496216003323886547304900854717248544045739347905744320436120637 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH2) = N3.frac (-75540094518125448712496216003323886547304900854717248544045739347905744320436120637) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-75540094518125448712496216003323886547304900854717248544045739347905744320436120637 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (747700903223351315957855345479044807397684718332509563936315640531434432571043963435849 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH2)) = N3.frac (747700903223351315957855345479044807397684718332509563936315640531434432571043963435849) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (747700903223351315957855345479044807397684718332509563936315640531434432571043963435849 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (747700903223351315957855345479044807397684718332509563936315640531434432571043963435849 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH2)) = q11EdgeS002G008082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F04AtanDown ^ 2) 1 4 q11EdgeS002G008082F04AtanH2 q11EdgeS002G008082F04AtanH1 q11EdgeS002G008082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_9855f86a7f665c15 : q11EdgeS002G008082F04AtanH0 = N3.frac (882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanH0_exact : hsum (-q11EdgeS002G008082F04AtanDown ^ 2) 0 6 = q11EdgeS002G008082F04AtanH0 := by
  have hBridge1 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge8 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (-596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F04AtanH0 = N3.frac (882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_9855f86a7f665c15
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F04AtanH1 = N3.frac (747700903223351315957855345479044807397684718332509563936315640531434432571043963435849) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_a10b572f9c519417
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-596409273365999769 : Int) * (747700903223351315957855345479044807397684718332509563936315640531434432571043963435849 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-148645250795513557611618580760914006831741252864034633112444531686288132907485296881153816978047393439627 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH1) = N3.frac (-148645250795513557611618580760914006831741252864034633112444531686288132907485296881153816978047393439627) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-148645250795513557611618580760914006831741252864034633112444531686288132907485296881153816978047393439627 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH1)) = N3.frac (882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F04AtanDown ^ 2)) * q11EdgeS002G008082F04AtanH1)) = q11EdgeS002G008082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F04AtanDown ^ 2) 0 5 q11EdgeS002G008082F04AtanH1 q11EdgeS002G008082F04AtanH0 q11EdgeS002G008082F04AtanH1_exact hBridge33
theorem q11EdgeS002G008082F04AtanP0_exact : (q11EdgeS002G008082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F04AtanP0 := by
  have hBridge1 : q11EdgeS002G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c9a4fd48b0e3c13 : q11EdgeS002G008082F04AtanP1 = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanP1_exact : (q11EdgeS002G008082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F04AtanP1 := by
  have hBridge1 : q11EdgeS002G008082F04AtanP1 = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3c9a4fd48b0e3c13
  have hBridge2 : q11EdgeS002G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge10 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (596409273365999769 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F04AtanP0 * (q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (596409273365999769 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (596409273365999769 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F04AtanP0 * (q11EdgeS002G008082F04AtanDown ^ 2)) = q11EdgeS002G008082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04AtanDown ^ 2) 0 q11EdgeS002G008082F04AtanP0 q11EdgeS002G008082F04AtanP1 q11EdgeS002G008082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_028d99db721f8934 : q11EdgeS002G008082F04AtanP2 = N3.frac (355704021356959841428871704908053361) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanP2_exact : (q11EdgeS002G008082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F04AtanP2 := by
  have hBridge1 : q11EdgeS002G008082F04AtanP2 = N3.frac (355704021356959841428871704908053361) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_028d99db721f8934
  have hBridge2 : q11EdgeS002G008082F04AtanP1 = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_3c9a4fd48b0e3c13
  have hBridge3 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge10 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (596409273365999769 : Int) * (596409273365999769 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (355704021356959841428871704908053361 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F04AtanP1 * (q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (355704021356959841428871704908053361) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355704021356959841428871704908053361 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (355704021356959841428871704908053361 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F04AtanP1 * (q11EdgeS002G008082F04AtanDown ^ 2)) = q11EdgeS002G008082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04AtanDown ^ 2) 1 q11EdgeS002G008082F04AtanP1 q11EdgeS002G008082F04AtanP2 q11EdgeS002G008082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ca8fcda100cee8ff : q11EdgeS002G008082F04AtanP3 = N3.frac (212145176910868482165807023239726310806200249365673609) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanP3_exact : (q11EdgeS002G008082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F04AtanP3 := by
  have hBridge1 : q11EdgeS002G008082F04AtanP3 = N3.frac (212145176910868482165807023239726310806200249365673609) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ca8fcda100cee8ff
  have hBridge2 : q11EdgeS002G008082F04AtanP2 = N3.frac (355704021356959841428871704908053361) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_028d99db721f8934
  have hBridge3 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge10 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355704021356959841428871704908053361 : Int) * (596409273365999769 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (212145176910868482165807023239726310806200249365673609 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F04AtanP2 * (q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (212145176910868482165807023239726310806200249365673609) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (212145176910868482165807023239726310806200249365673609 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (212145176910868482165807023239726310806200249365673609 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F04AtanP2 * (q11EdgeS002G008082F04AtanDown ^ 2)) = q11EdgeS002G008082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04AtanDown ^ 2) 2 q11EdgeS002G008082F04AtanP2 q11EdgeS002G008082F04AtanP3 q11EdgeS002G008082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_214c2c8751414e65 : q11EdgeS002G008082F04AtanP4 = N3.frac (126525350809512542990964430250765263951215395994891603334555194423396321) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanP4_exact : (q11EdgeS002G008082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F04AtanP4 := by
  have hBridge1 : q11EdgeS002G008082F04AtanP4 = N3.frac (126525350809512542990964430250765263951215395994891603334555194423396321) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_214c2c8751414e65
  have hBridge2 : q11EdgeS002G008082F04AtanP3 = N3.frac (212145176910868482165807023239726310806200249365673609) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_ca8fcda100cee8ff
  have hBridge3 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge10 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (212145176910868482165807023239726310806200249365673609 : Int) * (596409273365999769 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (126525350809512542990964430250765263951215395994891603334555194423396321 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F04AtanP3 * (q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (126525350809512542990964430250765263951215395994891603334555194423396321) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126525350809512542990964430250765263951215395994891603334555194423396321 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (126525350809512542990964430250765263951215395994891603334555194423396321 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F04AtanP3 * (q11EdgeS002G008082F04AtanDown ^ 2)) = q11EdgeS002G008082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04AtanDown ^ 2) 3 q11EdgeS002G008082F04AtanP3 q11EdgeS002G008082F04AtanP4 q11EdgeS002G008082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6498465fbcbda9c9 : q11EdgeS002G008082F04AtanP5 = N3.frac (75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanP5_exact : (q11EdgeS002G008082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F04AtanP5 := by
  have hBridge1 : q11EdgeS002G008082F04AtanP5 = N3.frac (75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_6498465fbcbda9c9
  have hBridge2 : q11EdgeS002G008082F04AtanP4 = N3.frac (126525350809512542990964430250765263951215395994891603334555194423396321) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_214c2c8751414e65
  have hBridge3 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge10 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126525350809512542990964430250765263951215395994891603334555194423396321 : Int) * (596409273365999769 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F04AtanP4 * (q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F04AtanP4 * (q11EdgeS002G008082F04AtanDown ^ 2)) = q11EdgeS002G008082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04AtanDown ^ 2) 4 q11EdgeS002G008082F04AtanP4 q11EdgeS002G008082F04AtanP5 q11EdgeS002G008082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_caeaf13f260c332b : q11EdgeS002G008082F04AtanP6 = N3.frac (45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanP6_exact : (q11EdgeS002G008082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F04AtanP6 := by
  have hBridge1 : q11EdgeS002G008082F04AtanP6 = N3.frac (45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_caeaf13f260c332b
  have hBridge2 : q11EdgeS002G008082F04AtanP5 = N3.frac (75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_6498465fbcbda9c9
  have hBridge3 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (772275387 : Int) * (772275387 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (596409273365999769 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F04AtanDown ^ 2) = (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanDown) := pow_two q11EdgeS002G008082F04AtanDown
  have hBridge10 : (q11EdgeS002G008082F04AtanDown ^ 2) = N3.frac (596409273365999769) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (75460892538679586418547895152013669325794180471089275061940291284918284875197774681449849 : Int) * (596409273365999769 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F04AtanP5 * (q11EdgeS002G008082F04AtanDown ^ 2)) = N3.frac (45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F04AtanP5 * (q11EdgeS002G008082F04AtanDown ^ 2)) = q11EdgeS002G008082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F04AtanDown ^ 2) 5 q11EdgeS002G008082F04AtanP5 q11EdgeS002G008082F04AtanP6 q11EdgeS002G008082F04AtanP5_exact hBridge19
def q11EdgeS002G008082F04AtanSeries : QI := ⟨((804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Rat) / (385 * 2 ^ 455)), ((804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Rat) / (385 * 2 ^ 455))⟩
def q11EdgeS002G008082F04AtanShifted : QI := ⟨((804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Rat) / (385 * 2 ^ 455)), ((804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Rat) / (385 * 2 ^ 455))⟩
def q11EdgeS002G008082F04AtanPositive : QI := ⟨((1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253 : Rat) / (7343292236328125 * 2 ^ 455)), ((1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171 : Rat) / (7343292236328125 * 2 ^ 455))⟩
def q11EdgeS002G008082F04AtanValue : QI := ⟨((1702400173991 : Rat) / 1099511627776), ((1702400173993 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bf8804552a3a8cdf : q11EdgeS002G008082F04AtanSeries.lo = N3.frac (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129) (((385 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22e908fad3b7d091 : q11EdgeS002G008082F04AtanSeries.hi = N3.frac (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439) (((385 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanSeries_exact : atser q11EdgeS002G008082F04AtanRatio = q11EdgeS002G008082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082F04AtanRatio q11EdgeS002G008082F04AtanDown q11EdgeS002G008082F04AtanUp q11EdgeS002G008082F04AtanH0 q11EdgeS002G008082F04AtanP6 q11EdgeS002G008082F04AtanSeries
    q11EdgeS002G008082F04AtanDown_exact q11EdgeS002G008082F04AtanUp_exact q11EdgeS002G008082F04AtanH0_exact q11EdgeS002G008082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F04AtanDown = N3.frac (772275387) (34359738368) := rfl
  have hBridge5 : q11EdgeS002G008082F04AtanUp = N3.frac (24712812385) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082F04AtanH0 = N3.frac (882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_9855f86a7f665c15
  have hBridge7 : q11EdgeS002G008082F04AtanP6 = N3.frac (45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_caeaf13f260c332b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (772275387 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 772275387 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (772275387 : Int) * (882848321905382018412554426110542558199845779576924198005859258632279019161159165810075989130420341930090613 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (681802029461779475652396595083082158913755922763085831284639587227776370214664610144573603005103163036733055099642231 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanH0) = N3.frac (681802029461779475652396595083082158913755922763085831284639587227776370214664610144573603005103163036733055099642231) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (772275387 : Int) * (45005576086543685753517376057496763949732530180476207851751824945693957448896405977179890390774470319084881 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (34756698689393470407704018206027847630527338291616443263004079237892054972408004648935713020152935295391289960123947 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanP6) = N3.frac (34756698689393470407704018206027847630527338291616443263004079237892054972408004648935713020152935295391289960123947) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34756698689393470407704018206027847630527338291616443263004079237892054972408004648935713020152935295391289960123947 : Int) * 1 * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (2673592206876420800592616785079065202348256791662803327923390710607081151723692665302747155396379638107022304624919 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanP6) / (13 : Rat)) = N3.frac (2673592206876420800592616785079065202348256791662803327923390710607081151723692665302747155396379638107022304624919) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((681802029461779475652396595083082158913755922763085831284639587227776370214664610144573603005103163036733055099642231 : Int) * ((1 * 2 ^ 455 : Nat) : Int) - (2673592206876420800592616785079065202348256791662803327923390710607081151723692665302747155396379638107022304624919 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((385 * 2 ^ 455 : Nat) : Int) : Int) = (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanH0) - ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanP6) / (13 : Rat))) = N3.frac (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129) (((385 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((681802029461779475652396595083082158913755922763085831284639587227776370214664610144573603005103163036733055099642231 : Int) * ((1 * 2 ^ 455 : Nat) : Int) + (2673592206876420800592616785079065202348256791662803327923390710607081151723692665302747155396379638107022304624919 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((385 * 2 ^ 455 : Nat) : Int) : Int) = (804929762970702441877546448889504536621250223799319354411148688040461835813849533803724419067268594805397338200231328127155366725065892759 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((1 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanH0) + ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanP6) / (13 : Rat))) = N3.frac (804929762970702441877546448889504536621250223799319354411148688040461835813849533803724419067268594805397338200231328127155366725065892759) (((385 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((24712812385 : Int) * 34359738368 - (772275387 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS002G008082F04AtanUp - q11EdgeS002G008082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((804929762970702441877546448889504536621250223799319354411148688040461835813849533803724419067268594805397338200231328127155366725065892759 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 455 : Nat) : Int)) * (((385 * 2 ^ 455 : Nat) : Int) : Int) = (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Int) * ((385 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanH0) + ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F04AtanUp - q11EdgeS002G008082F04AtanDown)) = N3.frac (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439) (((385 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082F04AtanSeries.lo = N3.frac (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129) (((385 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bf8804552a3a8cdf
  have hBridge52 : q11EdgeS002G008082F04AtanSeries.hi = N3.frac (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439) (((385 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_22e908fad3b7d091
  have hInt53 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Int) * ((385 * 2 ^ 455 : Nat) : Int) = (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Int) * ((385 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanH0) - ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanP6) / (13 : Rat))) = q11EdgeS002G008082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Int) * ((385 * 2 ^ 455 : Nat) : Int) = (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Int) * ((385 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanH0) + ((q11EdgeS002G008082F04AtanDown * q11EdgeS002G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F04AtanUp - q11EdgeS002G008082F04AtanDown)) = q11EdgeS002G008082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5032ab9ee7a6ea5b : q11EdgeS002G008082F04AtanShifted.lo = N3.frac (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129) (((385 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f2c9d25002e11a43 : q11EdgeS002G008082F04AtanShifted.hi = N3.frac (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439) (((385 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanShifted_exact : atanS q11EdgeS002G008082F04AtanReduced = q11EdgeS002G008082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082F04AtanReduced q11EdgeS002G008082F04AtanRatio q11EdgeS002G008082F04AtanIndex q11EdgeS002G008082F04AtanSeries q11EdgeS002G008082F04AtanShifted
    q11EdgeS002G008082F04AtanIndex_exact q11EdgeS002G008082F04AtanRatio_exact q11EdgeS002G008082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F04AtanSeries.lo = N3.frac (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129) (((385 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bf8804552a3a8cdf
  have hBridge5 : q11EdgeS002G008082F04AtanSeries.hi = N3.frac (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439) (((385 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_22e908fad3b7d091
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 455 : Nat) : Int) + (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Int) * 1) * (((385 * 2 ^ 455 : Nat) : Int) : Int) = (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Int) * 1 * ((385 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082F04AtanSeries.lo) = N3.frac (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129) (((385 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 455 : Nat) : Int) + (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Int) * 1) * (((385 * 2 ^ 455 : Nat) : Int) : Int) = (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Int) * 1 * ((385 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082F04AtanSeries.hi) = N3.frac (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439) (((385 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082F04AtanShifted.lo = N3.frac (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129) (((385 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5032ab9ee7a6ea5b
  have hBridge17 : q11EdgeS002G008082F04AtanShifted.hi = N3.frac (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439) (((385 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f2c9d25002e11a43
  have hInt18 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Int) * ((385 * 2 ^ 455 : Nat) : Int) = (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Int) * ((385 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082F04AtanSeries.lo) = q11EdgeS002G008082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Int) * ((385 * 2 ^ 455 : Nat) : Int) = (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Int) * ((385 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082F04AtanSeries.hi) = q11EdgeS002G008082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5886f51df560efdf : q11EdgeS002G008082F04AtanPositive.lo = N3.frac (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253) (((7343292236328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c03bf6ba0bb96ef6 : q11EdgeS002G008082F04AtanPositive.hi = N3.frac (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171) (((7343292236328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS002G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F04AtanPositive_exact : atanP q11EdgeS002G008082F04AtanMagnitude = q11EdgeS002G008082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082F04AtanMagnitude q11EdgeS002G008082F04AtanReduced q11EdgeS002G008082F04AtanShifted q11EdgeS002G008082F04AtanPositive
    q11EdgeS002G008082F04AtanReduced_exact q11EdgeS002G008082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F04AtanMagnitude = N3.frac (34632517373610230769101) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (1 : Int) * 778406414850000000000 < (34632517373610230769101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33854110958760230769100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082F04AtanShifted.lo = N3.frac (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129) (((385 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5032ab9ee7a6ea5b
  have hBridge24 : q11EdgeS002G008082F04AtanShifted.hi = N3.frac (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439) (((385 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_f2c9d25002e11a43
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 455 : Nat) : Int) - (804929763003279280019529899845854923001105180642063137187628466526809328444972251195849842189533919095866507437520623055748517822299628439 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 455 : Nat) : Int) : Int) = (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253 : Int) * 100000000000000000000 * ((385 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F04AtanShifted.hi) = N3.frac (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253) (((7343292236328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 455 : Nat) : Int) - (804929762970702441875487782890209692604793908874808474205340530310881477251348522956556966580441351453114222890576115805812959550504705129 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 455 : Nat) : Int) : Int) = (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171 : Int) * 200000000000000000000 * ((385 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F04AtanShifted.lo) = N3.frac (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171) (((7343292236328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082F04AtanPositive.lo = N3.frac (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253) (((7343292236328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5886f51df560efdf
  have hBridge46 : q11EdgeS002G008082F04AtanPositive.hi = N3.frac (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171) (((7343292236328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c03bf6ba0bb96ef6
  have hInt47 : (((7343292236328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253 : Int) * ((7343292236328125 * 2 ^ 455 : Nat) : Int) = (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253 : Int) * ((7343292236328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F04AtanShifted.hi) = q11EdgeS002G008082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171 : Int) * ((7343292236328125 * 2 ^ 455 : Nat) : Int) = (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171 : Int) * ((7343292236328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F04AtanShifted.lo) = q11EdgeS002G008082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082F04AtanValue_exact : atanI q11EdgeS002G008082F04AtanArgument = q11EdgeS002G008082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082F04AtanArgument q11EdgeS002G008082F04AtanMagnitude q11EdgeS002G008082F04AtanPositive q11EdgeS002G008082F04AtanValue
    q11EdgeS002G008082F04AtanMagnitude_exact q11EdgeS002G008082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F04AtanArgument = N3.frac (34632517373610230769101) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (0 : Int) * 778406414850000000000 ≤ (34632517373610230769101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34632517373610230769101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F04AtanPositive.lo = N3.frac (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253) (((7343292236328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_5886f51df560efdf
  have hBridge10 : q11EdgeS002G008082F04AtanPositive.hi = N3.frac (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171) (((7343292236328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_c03bf6ba0bb96ef6
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1702400173991 : Int) * ((7343292236328125 * 2 ^ 455 : Nat) : Int) ≤ (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 542048488413936208708680250050669348637642314392710505863447162527188346953666896660510671645442572558934946044452490419911124257393145740463720605155328 rfl
  have hInt13 : (1057792948169996623153989280820492885965475005052796299592912071994290795331643223305454759588746575381670865567238112139790335716976507278480576811253253 : Int) * 1099511627776 < ((1702400173991 : Int)+1) * ((7343292236328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141137324217432572691441004922186475889095780979890698258559006136254343289639256856539022018617419484262248336437349678748108230440454259536279394844671 rfl
  have hBridge14 : (rdn q11EdgeS002G008082F04AtanPositive.lo) = N3.frac (1702400173991) 1099511627776 := root129_rdn_cert (1702400173991 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1702400173993 : Int)-1) * ((7343292236328125 * 2 ^ 455 : Nat) : Int) < (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 542048492212963288485140210619647453298223940450202542246289659605272763004531443104588453859958251185939202147397985834806905034776591479607438864285695 rfl
  have hInt17 : (1057792948170617977034359138200827411421477520045145141837003585961600423269856245791519716181310849520127701494110667868781032501865326201530940844786171 : Int) * 1099511627776 ≤ (1702400173993 : Int) * ((7343292236328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141137320418405492914981044353208371228514154922398661875716509058169927238774710412461239804101740857257992233491854263852327453057008520392561135714304 rfl
  have hBridge18 : (rup q11EdgeS002G008082F04AtanPositive.hi) = N3.frac (1702400173993) 1099511627776 := root129_rup_cert (1702400173993 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082F04AtanValue.lo = N3.frac (1702400173991) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082F04AtanValue.hi = N3.frac (1702400173993) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1702400173991 : Int) * 1099511627776 = (1702400173991 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082F04AtanPositive.lo) = q11EdgeS002G008082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1702400173993 : Int) * 1099511627776 = (1702400173993 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082F04AtanPositive.hi) = q11EdgeS002G008082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082F04 : EV := ⟨⟨((1830362839783 : Rat) / 274877906944), ((3660725679691 : Rat) / 549755813888)⟩, ⟨((265394153025 : Rat) / 137438953472), ((530788306059 : Rat) / 274877906944)⟩, ⟨((1702400173991 : Rat) / 1099511627776), ((1702400173993 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082F04AtU_exact : edge q11EdgeS002G008082F04U q11EdgeS002G008082Y = q11EdgeS002G008082F04 := by
  refine q11Edge082_exact q11EdgeS002G008082F04U q11EdgeS002G008082Y q11EdgeS002G008082F04LogArgument q11EdgeS002G008082F04AtanArgument q11EdgeS002G008082F04LogValue q11EdgeS002G008082F04AtanValue q11EdgeS002G008082F04
    q11EdgeS002G008082F04LogArgument_exact q11EdgeS002G008082F04AtanArgument_exact q11EdgeS002G008082F04LogValue_exact q11EdgeS002G008082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F04U = N3.frac (34632517373610230769101) (5023108504669233245000) := rfl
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
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (34632517373610230769101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34632517373610230769101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082F04LogValue.lo = N3.frac (265394153025) (68719476736) := rfl
  have hBridge25 : q11EdgeS002G008082F04LogValue.hi = N3.frac (530788306059) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (265394153025 : Int) * (137438953472 : Int) = (265394153025 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.lo) = N3.frac (265394153025) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (530788306059 : Int) * (274877906944 : Int) = (530788306059 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.hi) = N3.frac (530788306059) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082F04AtanValue.lo = N3.frac (1702400173991) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082F04AtanValue.hi = N3.frac (1702400173993) (1099511627776) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((265394153025 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (127955199553 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.lo) - (1 : Rat)) = N3.frac (127955199553) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34632517373610230769101 : Int) * (127955199553 : Int) * (690370776058042242709470576640000 : Int) = (4431410671563036534102699121411853 : Int) * 5023108504669233245000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS002G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.lo) - (1 : Rat))) = N3.frac (4431410671563036534102699121411853) (690370776058042242709470576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1702400173991 : Int) * (8629634700725528033868382208 : Int) = (2070561275119297697134921875 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082F04AtanValue.lo) = N3.frac (2070561275119297697134921875) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4431410671563036534102699121411853 : Int) * 8629634700725528033868382208 + (2070561275119297697134921875 : Int) * 690370776058042242709470576640000) * (690370776058042242709470576640000 : Int) = (4597055573572580349873492871411853 : Int) * 690370776058042242709470576640000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F04AtanValue.lo)) = N3.frac (4597055573572580349873492871411853) (690370776058042242709470576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((530788306059 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (255910399115 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.hi) - (1 : Rat)) = N3.frac (255910399115) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (276148310423216897083788230656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34632517373610230769101 : Int) * (255910399115 : Int) * (276148310423216897083788230656000 : Int) = (1772564268687553144913578063949123 : Int) * 5023108504669233245000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.hi) - (1 : Rat))) = N3.frac (1772564268687553144913578063949123) (276148310423216897083788230656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1702400173993 : Int) * (8629634700725528033868382208 : Int) = (2070561275121730217181328125 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082F04AtanValue.hi) = N3.frac (2070561275121730217181328125) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (276148310423216897083788230656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (276148310423216897083788230656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1772564268687553144913578063949123 : Int) * 8629634700725528033868382208 + (2070561275121730217181328125 : Int) * 276148310423216897083788230656000) * (276148310423216897083788230656000 : Int) = (1838822229491448511863380563949123 : Int) * 276148310423216897083788230656000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F04AtanValue.hi)) = N3.frac (1838822229491448511863380563949123) (276148310423216897083788230656000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (690370776058042242709470576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7321451359132 : Int) * 690370776058042242709470576640000 ≤ (4597055573572580349873492871411853 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 354164965632971171686977453948928 rfl
  have hInt80 : (4597055573572580349873492871411853 : Int) * 1099511627776 < ((7321451359132 : Int)+1) * 690370776058042242709470576640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 336205810425071071022493122691071 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F04AtanValue.lo))) = N3.frac (7321451359132) 1099511627776 := root129_rdn_cert (7321451359132 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (276148310423216897083788230656000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7321451359382 : Int)-1) * 276148310423216897083788230656000 < (1838822229491448511863380563949123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8263373888294800361115193704447 rfl
  have hInt84 : (1838822229491448511863380563949123 : Int) * 1099511627776 ≤ (7321451359382 : Int) * 276148310423216897083788230656000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267884936534922096722673036951552 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F04AtanValue.hi))) = N3.frac (7321451359382) 1099511627776 := root129_rup_cert (7321451359382 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082F04.g.lo = N3.frac (1830362839783) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7321451359132 : Int) * 274877906944 = (1830362839783 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F04AtanValue.lo))) = q11EdgeS002G008082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082F04.g.hi = N3.frac (3660725679691) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7321451359382 : Int) * 549755813888 = (3660725679691 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F04AtanValue.hi))) = q11EdgeS002G008082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082F04.l.lo = N3.frac (265394153025) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (265394153025 : Int) * 137438953472 = (265394153025 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.lo) = q11EdgeS002G008082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082F04.l.hi = N3.frac (530788306059) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (530788306059 : Int) * 274877906944 = (530788306059 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F04LogValue.hi) = q11EdgeS002G008082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082F04.a.lo = N3.frac (1702400173991) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1702400173991 : Int) * 1099511627776 = (1702400173991 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082F04AtanValue.lo = q11EdgeS002G008082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082F04.a.hi = N3.frac (1702400173993) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1702400173993 : Int) * 1099511627776 = (1702400173993 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082F04AtanValue.hi = q11EdgeS002G008082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082F04_exact : edge (q11EdgeS002G008082X + frequencyEdge 4) q11EdgeS002G008082Y = q11EdgeS002G008082F04 := by
  rw [q11EdgeS002G008082F04U_exact]
  exact q11EdgeS002G008082F04AtU_exact

end Li2Lean.P0.Q11Data
end
