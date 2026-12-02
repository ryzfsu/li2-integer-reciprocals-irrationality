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
def q11EdgeS002G008082F01U : Rat := ((19563191859602531034101 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082F01LogArgument : Rat := ((383324392282298366624124612814572820424878201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082F01AtanArgument : Rat := ((19563191859602531034101 : Rat) / 778406414850000000000)
theorem q11EdgeS002G008082F01U_exact : q11EdgeS002G008082X + frequencyEdge 1 = q11EdgeS002G008082F01U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 2 + (3 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (19563191859602531034101 : Int) * 5023108504669233245000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G008082X + frequencyEdge 1) = N3.frac (19563191859602531034101) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082F01U = N3.frac (19563191859602531034101) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19563191859602531034101 : Int) * 5023108504669233245000 = (19563191859602531034101 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X + frequencyEdge 1) = q11EdgeS002G008082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082F01LogArgument_exact : q11EdgeS002G008082F01U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082F01LogArgument := by
  have hBridge1 : q11EdgeS002G008082F01U = N3.frac (19563191859602531034101) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19563191859602531034101 : Int) * (19563191859602531034101 : Int) * (25231619049680380424685904096213230025000000 : Int) = (382718475735618736323602112814572820424878201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082F01U * q11EdgeS002G008082F01U) = N3.frac (382718475735618736323602112814572820424878201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01U ^ 2) = (q11EdgeS002G008082F01U * q11EdgeS002G008082F01U) := pow_two q11EdgeS002G008082F01U
  have hBridge8 : (q11EdgeS002G008082F01U ^ 2) = N3.frac (382718475735618736323602112814572820424878201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((382718475735618736323602112814572820424878201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (383324392282298366624124612814572820424878201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082F01U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (383324392282298366624124612814572820424878201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082F01LogArgument = N3.frac (383324392282298366624124612814572820424878201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (383324392282298366624124612814572820424878201 : Int) * 25231619049680380424685904096213230025000000 = (383324392282298366624124612814572820424878201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082F01U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082F01AtanArgument_exact : q11EdgeS002G008082F01U / q11EdgeS002G008082Y = q11EdgeS002G008082F01AtanArgument := by
  have hBridge1 : q11EdgeS002G008082F01U = N3.frac (19563191859602531034101) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19563191859602531034101 : Int) * 1004621700933846649 * (778406414850000000000 : Int) = (19563191859602531034101 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082F01U / q11EdgeS002G008082Y) = N3.frac (19563191859602531034101) (778406414850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082F01AtanArgument = N3.frac (19563191859602531034101) (778406414850000000000) := rfl
  have hInt10 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19563191859602531034101 : Int) * 778406414850000000000 = (19563191859602531034101 : Int) * 778406414850000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082F01U / q11EdgeS002G008082Y) = q11EdgeS002G008082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082F01LogK : Int := 4
def q11EdgeS002G008082F01LogDown : Rat := ((522000819803 : Rat) / 549755813888)
def q11EdgeS002G008082F01LogUp : Rat := ((1044001639607 : Rat) / 1099511627776)
def q11EdgeS002G008082F01LogY : Rat := ((-27754994085 : Rat) / 1071756633691)
theorem q11EdgeS002G008082F01LogK_exact : logRed q11EdgeS002G008082F01LogArgument = q11EdgeS002G008082F01LogK := by
  have hBridge1 : q11EdgeS002G008082F01LogArgument = N3.frac (383324392282298366624124612814572820424878201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7526213220751552230588321916506353057638199 : Int) * 383324392282298366624124612814572820424878201 + (114339912288273610215932484397401757897287492 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082F01LogArgument.num = (383324392282298366624124612814572820424878201 : Int) ∧ q11EdgeS002G008082F01LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (-7526213220751552230588321916506353057638199) (114339912288273610215932484397401757897287492) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 383324392282298366624124612814572820424878201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (383324392282298366624124612814572820424878201 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 383324392282298366624124612814572820424878201 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (403705904794886086794974465539411680400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (383324392282298366624124612814572820424878201 : Int) * 1 * (403705904794886086794974465539411680400000000 : Int) = (383324392282298366624124612814572820424878201 : Int) * 25231619049680380424685904096213230025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082F01LogArgument / pow2z (4 : Int)) = N3.frac (383324392282298366624124612814572820424878201) (403705904794886086794974465539411680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (403705904794886086794974465539411680400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403705904794886086794974465539411680399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (383324392282298366624124612814572820424878201 : Int) * 3 ≤ (4 : Int) * 403705904794886086794974465539411680400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 464850442332649247307524023713928260325365397 rfl
  have hBridge42 : (q11EdgeS002G008082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (403705904794886086794974465539411680400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 403705904794886086794974465539411680399999999 rfl
  have hInt45 : (2 : Int) * 403705904794886086794974465539411680400000000 ≤ (383324392282298366624124612814572820424878201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342561367257122926282424907364895100474634603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G008082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS002G008082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 383324392282298366624124612814572820424878201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G008082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS002G008082F01LogDown_exact : rdn (q11EdgeS002G008082F01LogArgument / pow2z q11EdgeS002G008082F01LogK) = q11EdgeS002G008082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogArgument = N3.frac (383324392282298366624124612814572820424878201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (403705904794886086794974465539411680400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383324392282298366624124612814572820424878201 : Int) * 1 * (403705904794886086794974465539411680400000000 : Int) = (383324392282298366624124612814572820424878201 : Int) * 25231619049680380424685904096213230025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F01LogArgument / pow2z q11EdgeS002G008082F01LogK) = N3.frac (383324392282298366624124612814572820424878201) (403705904794886086794974465539411680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (403705904794886086794974465539411680400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1044001639606 : Int) * 403705904794886086794974465539411680400000000 ≤ (383324392282298366624124612814572820424878201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71037059446715402767371089217516785648510976 rfl
  have hInt18 : (383324392282298366624124612814572820424878201 : Int) * 1099511627776 < ((1044001639606 : Int)+1) * 403705904794886086794974465539411680400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332668845348170684027603376321894894751489023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082F01LogArgument / pow2z q11EdgeS002G008082F01LogK)) = N3.frac (1044001639606) 1099511627776 := root129_rdn_cert (1044001639606 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F01LogDown = N3.frac (522000819803) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044001639606 : Int) * 549755813888 = (522000819803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082F01LogArgument / pow2z q11EdgeS002G008082F01LogK)) = q11EdgeS002G008082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F01LogUp_exact : rup (q11EdgeS002G008082F01LogArgument / pow2z q11EdgeS002G008082F01LogK) = q11EdgeS002G008082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS002G008082F01LogK]
  have hBridge8 : pow2z q11EdgeS002G008082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogArgument = N3.frac (383324392282298366624124612814572820424878201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (403705904794886086794974465539411680400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (383324392282298366624124612814572820424878201 : Int) * 1 * (403705904794886086794974465539411680400000000 : Int) = (383324392282298366624124612814572820424878201 : Int) * 25231619049680380424685904096213230025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F01LogArgument / pow2z q11EdgeS002G008082F01LogK) = N3.frac (383324392282298366624124612814572820424878201) (403705904794886086794974465539411680400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (403705904794886086794974465539411680400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1044001639607 : Int)-1) * 403705904794886086794974465539411680400000000 < (383324392282298366624124612814572820424878201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71037059446715402767371089217516785648510975 rfl
  have hInt18 : (383324392282298366624124612814572820424878201 : Int) * 1099511627776 ≤ (1044001639607 : Int) * 403705904794886086794974465539411680400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332668845348170684027603376321894894751489024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082F01LogArgument / pow2z q11EdgeS002G008082F01LogK)) = N3.frac (1044001639607) 1099511627776 := root129_rup_cert (1044001639607 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082F01LogUp = N3.frac (1044001639607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1044001639607 : Int) * 1099511627776 = (1044001639607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082F01LogArgument / pow2z q11EdgeS002G008082F01LogK)) = q11EdgeS002G008082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082F01LogY_exact : logCoordinate q11EdgeS002G008082F01LogDown = q11EdgeS002G008082F01LogY := by
  have hBridge1 : q11EdgeS002G008082F01LogDown = N3.frac (522000819803) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((522000819803 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-27754994085 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082F01LogDown - (1 : Rat)) = N3.frac (-27754994085) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((522000819803 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1071756633691 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082F01LogDown + (1 : Rat)) = N3.frac (1071756633691) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27754994085 : Int) * 549755813888 * (1071756633691 : Int) = (-27754994085 : Int) * 549755813888 * (1071756633691 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082F01LogDown - (1 : Rat)) / (q11EdgeS002G008082F01LogDown + (1 : Rat))) = N3.frac (-27754994085) (1071756633691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082F01LogDown = ((q11EdgeS002G008082F01LogDown - (1 : Rat)) / (q11EdgeS002G008082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082F01LogDown = N3.frac (-27754994085) (1071756633691) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt23 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27754994085 : Int) * 1071756633691 = (-27754994085 : Int) * 1071756633691 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082F01LogDown = q11EdgeS002G008082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082F01LogH0 : Rat := ((22001465072477727527316881691802080977793801253499027356885439554024315051652743149939480176088515699376441208650031131236 : Rat) / 21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411)
def q11EdgeS002G008082F01LogH1 : Rat := ((19157415970161072748516986790890878971181917032844306790993533848946670498551748688660372775188491 : Rat) / 57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593)
def q11EdgeS002G008082F01LogH2 : Rat := ((16679301731875297051349091934493673203568861389699736444994293852460662176 : Rat) / 83356557604552809612768386284035062604435356542424852343679343703147550255)
def q11EdgeS002G008082F01LogH3 : Rat := ((14521250039630058596574882840378772440784959747271 : Rat) / 101595727908239821184290136415962915492886177756797)
def q11EdgeS002G008082F01LogH4 : Rat := ((12642218157737233384003316 : Rat) / 113717565904205771272064619)
def q11EdgeS002G008082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F01LogP1 : Rat := ((770339696658384987225 : Rat) / 1148662281860664356283481)
def q11EdgeS002G008082F01LogP2 : Rat := ((593423248247732598253211558603263413200625 : Rat) / 1319425037769348327068703070337180720686833477361)
def q11EdgeS002G008082F01LogP3 : Rat := ((457137485045191820144270553414280871659123770653403386987015625 : Rat) / 1515573774628232902050334296073364774626097391680451860794169885511773641)
def q11EdgeS002G008082F01LogP4 : Rat := ((352151151560890070243171299312268954699109412931370554793282791353968013506500390625 : Rat) / 1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321)
def q11EdgeS002G008082F01LogP5 : Rat := ((271276011271317013622228872494817964174344563653627716594506460852963801019715975963479637136098134765625 : Rat) / 1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401)
def q11EdgeS002G008082F01LogP6 : Rat := ((208974680233442975008690656502677139290930361385814577712428145838488091910391029667803355581456095723916199794012343994140625 : Rat) / 2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881)
theorem q11EdgeS002G008082F01LogH6_exact : hsum (q11EdgeS002G008082F01LogY ^ 2) 6 0 = q11EdgeS002G008082F01LogH6 := by
  have hBridge1 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt2 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge6 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge8 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082F01LogH5_exact : hsum (q11EdgeS002G008082F01LogY ^ 2) 5 1 = q11EdgeS002G008082F01LogH5 := by
  have hBridge1 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt2 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge6 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge8 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (770339696658384987225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1148662281860664356283481 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH6)) = q11EdgeS002G008082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 5 0 q11EdgeS002G008082F01LogH6 q11EdgeS002G008082F01LogH5 q11EdgeS002G008082F01LogH6_exact hBridge32
theorem q11EdgeS002G008082F01LogH4_exact : hsum (q11EdgeS002G008082F01LogY ^ 2) 4 2 = q11EdgeS002G008082F01LogH4 := by
  have hBridge1 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt2 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge6 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge8 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogH4 = N3.frac (12642218157737233384003316) (113717565904205771272064619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12635285100467307919118291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (770339696658384987225 : Int) * (1 : Int) * (12635285100467307919118291 : Int) = (770339696658384987225 : Int) * 1148662281860664356283481 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH5) = N3.frac (770339696658384987225) (12635285100467307919118291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12635285100467307919118291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (113717565904205771272064619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12635285100467307919118291 + (770339696658384987225 : Int) * 9) * (113717565904205771272064619 : Int) = (12642218157737233384003316 : Int) * 9 * 12635285100467307919118291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH5)) = N3.frac (12642218157737233384003316) (113717565904205771272064619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (113717565904205771272064619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (113717565904205771272064619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12642218157737233384003316 : Int) * 113717565904205771272064619 = (12642218157737233384003316 : Int) * 113717565904205771272064619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH5)) = q11EdgeS002G008082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 4 1 q11EdgeS002G008082F01LogH5 q11EdgeS002G008082F01LogH4 q11EdgeS002G008082F01LogH5_exact hBridge32
theorem q11EdgeS002G008082F01LogH3_exact : hsum (q11EdgeS002G008082F01LogY ^ 2) 3 3 = q11EdgeS002G008082F01LogH3 := by
  have hBridge1 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt2 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge6 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge8 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogH3 = N3.frac (14521250039630058596574882840378772440784959747271) (101595727908239821184290136415962915492886177756797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F01LogH4 = N3.frac (12642218157737233384003316) (113717565904205771272064619) := rfl
  have hInt19 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (113717565904205771272064619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14513675415462831597755733773708987927555168250971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (770339696658384987225 : Int) * (12642218157737233384003316 : Int) * (14513675415462831597755733773708987927555168250971 : Int) = (1082089166746714117021295238540644747113070900 : Int) * 1148662281860664356283481 * 113717565904205771272064619 := rfl
  have hBridge23 : ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH4) = N3.frac (1082089166746714117021295238540644747113070900) (14513675415462831597755733773708987927555168250971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14513675415462831597755733773708987927555168250971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101595727908239821184290136415962915492886177756797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14513675415462831597755733773708987927555168250971 + (1082089166746714117021295238540644747113070900 : Int) * 7) * (101595727908239821184290136415962915492886177756797 : Int) = (14521250039630058596574882840378772440784959747271 : Int) * 7 * 14513675415462831597755733773708987927555168250971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH4)) = N3.frac (14521250039630058596574882840378772440784959747271) (101595727908239821184290136415962915492886177756797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101595727908239821184290136415962915492886177756797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101595727908239821184290136415962915492886177756797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14521250039630058596574882840378772440784959747271 : Int) * 101595727908239821184290136415962915492886177756797 = (14521250039630058596574882840378772440784959747271 : Int) * 101595727908239821184290136415962915492886177756797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH4)) = q11EdgeS002G008082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 3 2 q11EdgeS002G008082F01LogH4 q11EdgeS002G008082F01LogH3 q11EdgeS002G008082F01LogH4_exact hBridge32
theorem q11EdgeS002G008082F01LogH2_exact : hsum (q11EdgeS002G008082F01LogY ^ 2) 2 4 = q11EdgeS002G008082F01LogH2 := by
  have hBridge1 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt2 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge6 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge8 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogH2 = N3.frac (16679301731875297051349091934493673203568861389699736444994293852460662176) (83356557604552809612768386284035062604435356542424852343679343703147550255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F01LogH3 = N3.frac (14521250039630058596574882840378772440784959747271) (101595727908239821184290136415962915492886177756797) := rfl
  have hInt19 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101595727908239821184290136415962915492886177756797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16671311520910561922553677256807012520887071308484970468735868740629510051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (770339696658384987225 : Int) * (14521250039630058596574882840378772440784959747271 : Int) * (16671311520910561922553677256807012520887071308484970468735868740629510051 : Int) = (1598042192947025759082935537332136536358016242953195251685022366230425 : Int) * 1148662281860664356283481 * 101595727908239821184290136415962915492886177756797 := rfl
  have hBridge23 : ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH3) = N3.frac (1598042192947025759082935537332136536358016242953195251685022366230425) (16671311520910561922553677256807012520887071308484970468735868740629510051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16671311520910561922553677256807012520887071308484970468735868740629510051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83356557604552809612768386284035062604435356542424852343679343703147550255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16671311520910561922553677256807012520887071308484970468735868740629510051 + (1598042192947025759082935537332136536358016242953195251685022366230425 : Int) * 5) * (83356557604552809612768386284035062604435356542424852343679343703147550255 : Int) = (16679301731875297051349091934493673203568861389699736444994293852460662176 : Int) * 5 * 16671311520910561922553677256807012520887071308484970468735868740629510051 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH3)) = N3.frac (16679301731875297051349091934493673203568861389699736444994293852460662176) (83356557604552809612768386284035062604435356542424852343679343703147550255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83356557604552809612768386284035062604435356542424852343679343703147550255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83356557604552809612768386284035062604435356542424852343679343703147550255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16679301731875297051349091934493673203568861389699736444994293852460662176 : Int) * 83356557604552809612768386284035062604435356542424852343679343703147550255 = (16679301731875297051349091934493673203568861389699736444994293852460662176 : Int) * 83356557604552809612768386284035062604435356542424852343679343703147550255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH3)) = q11EdgeS002G008082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 2 3 q11EdgeS002G008082F01LogH3 q11EdgeS002G008082F01LogH2 q11EdgeS002G008082F01LogH3_exact hBridge32
theorem q11EdgeS002G008082F01LogH1_exact : hsum (q11EdgeS002G008082F01LogY ^ 2) 1 5 = q11EdgeS002G008082F01LogH1 := by
  have hBridge1 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt2 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge6 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge8 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogH1 = N3.frac (19157415970161072748516986790890878971181917032844306790993533848946670498551748688660372775188491) (57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F01LogH2 = N3.frac (16679301731875297051349091934493673203568861389699736444994293852460662176) (83356557604552809612768386284035062604435356542424852343679343703147550255) := rfl
  have hInt19 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83356557604552809612768386284035062604435356542424852343679343703147550255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19149706733219108853498121634673795295066796502624117325712664479882292908296227440101836294767531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (770339696658384987225 : Int) * (16679301731875297051349091934493673203568861389699736444994293852460662176 : Int) * (19149706733219108853498121634673795295066796502624117325712664479882292908296227440101836294767531 : Int) = (2569745647321298339621718739027892038373510073396488426956456354792530085173749519512160140320 : Int) * 1148662281860664356283481 * 83356557604552809612768386284035062604435356542424852343679343703147550255 := rfl
  have hBridge23 : ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH2) = N3.frac (2569745647321298339621718739027892038373510073396488426956456354792530085173749519512160140320) (19149706733219108853498121634673795295066796502624117325712664479882292908296227440101836294767531) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19149706733219108853498121634673795295066796502624117325712664479882292908296227440101836294767531 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19149706733219108853498121634673795295066796502624117325712664479882292908296227440101836294767531 + (2569745647321298339621718739027892038373510073396488426956456354792530085173749519512160140320 : Int) * 3) * (57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593 : Int) = (19157415970161072748516986790890878971181917032844306790993533848946670498551748688660372775188491 : Int) * 3 * 19149706733219108853498121634673795295066796502624117325712664479882292908296227440101836294767531 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH2)) = N3.frac (19157415970161072748516986790890878971181917032844306790993533848946670498551748688660372775188491) (57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19157415970161072748516986790890878971181917032844306790993533848946670498551748688660372775188491 : Int) * 57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593 = (19157415970161072748516986790890878971181917032844306790993533848946670498551748688660372775188491 : Int) * 57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH2)) = q11EdgeS002G008082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 1 4 q11EdgeS002G008082F01LogH2 q11EdgeS002G008082F01LogH1 q11EdgeS002G008082F01LogH2_exact hBridge32
theorem q11EdgeS002G008082F01LogH0_exact : hsum (q11EdgeS002G008082F01LogY ^ 2) 0 6 = q11EdgeS002G008082F01LogH0 := by
  have hBridge1 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt2 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge6 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge8 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082F01LogH0 = N3.frac (22001465072477727527316881691802080977793801253499027356885439554024315051652743149939480176088515699376441208650031131236) (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082F01LogH1 = N3.frac (19157415970161072748516986790890878971181917032844306790993533848946670498551748688660372775188491) (57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593) := rfl
  have hInt19 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (770339696658384987225 : Int) * (19157415970161072748516986790890878971181917032844306790993533848946670498551748688660372775188491 : Int) * (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 : Int) = (4919239335737460306968322972685182420616418608529710965841634411721848866754293753662102550756816177198316148000675825 : Int) * 1148662281860664356283481 * 57449120199657326560494364904021385885200389507872351977137993439646878724888682320305508884302593 := rfl
  have hBridge23 : ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH1) = N3.frac (4919239335737460306968322972685182420616418608529710965841634411721848866754293753662102550756816177198316148000675825) (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 + (4919239335737460306968322972685182420616418608529710965841634411721848866754293753662102550756816177198316148000675825 : Int) * 1) * (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 : Int) = (22001465072477727527316881691802080977793801253499027356885439554024315051652743149939480176088515699376441208650031131236 : Int) * 1 * 21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH1)) = N3.frac (22001465072477727527316881691802080977793801253499027356885439554024315051652743149939480176088515699376441208650031131236) (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22001465072477727527316881691802080977793801253499027356885439554024315051652743149939480176088515699376441208650031131236 : Int) * 21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 = (22001465072477727527316881691802080977793801253499027356885439554024315051652743149939480176088515699376441208650031131236 : Int) * 21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082F01LogY ^ 2) * q11EdgeS002G008082F01LogH1)) = q11EdgeS002G008082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 0 5 q11EdgeS002G008082F01LogH1 q11EdgeS002G008082F01LogH0 q11EdgeS002G008082F01LogH1_exact hBridge32
theorem q11EdgeS002G008082F01LogP0_exact : (q11EdgeS002G008082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F01LogP0 := by
  have hBridge1 : q11EdgeS002G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082F01LogP1_exact : (q11EdgeS002G008082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F01LogP1 := by
  have hBridge1 : q11EdgeS002G008082F01LogP1 = N3.frac (770339696658384987225) (1148662281860664356283481) := rfl
  have hBridge2 : q11EdgeS002G008082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt4 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge8 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge10 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (770339696658384987225 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1 * 1148662281860664356283481 := rfl
  have hBridge15 : (q11EdgeS002G008082F01LogP0 * (q11EdgeS002G008082F01LogY ^ 2)) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (770339696658384987225 : Int) * 1148662281860664356283481 = (770339696658384987225 : Int) * 1148662281860664356283481 := rfl
  have hBridge19 : (q11EdgeS002G008082F01LogP0 * (q11EdgeS002G008082F01LogY ^ 2)) = q11EdgeS002G008082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 0 q11EdgeS002G008082F01LogP0 q11EdgeS002G008082F01LogP1 q11EdgeS002G008082F01LogP0_exact hBridge19
theorem q11EdgeS002G008082F01LogP2_exact : (q11EdgeS002G008082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F01LogP2 := by
  have hBridge1 : q11EdgeS002G008082F01LogP2 = N3.frac (593423248247732598253211558603263413200625) (1319425037769348327068703070337180720686833477361) := rfl
  have hBridge2 : q11EdgeS002G008082F01LogP1 = N3.frac (770339696658384987225) (1148662281860664356283481) := rfl
  have hBridge3 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt4 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge8 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge10 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge9.trans hBridge8
  have hInt11 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1319425037769348327068703070337180720686833477361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (770339696658384987225 : Int) * (770339696658384987225 : Int) * (1319425037769348327068703070337180720686833477361 : Int) = (593423248247732598253211558603263413200625 : Int) * 1148662281860664356283481 * 1148662281860664356283481 := rfl
  have hBridge15 : (q11EdgeS002G008082F01LogP1 * (q11EdgeS002G008082F01LogY ^ 2)) = N3.frac (593423248247732598253211558603263413200625) (1319425037769348327068703070337180720686833477361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1319425037769348327068703070337180720686833477361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1319425037769348327068703070337180720686833477361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (593423248247732598253211558603263413200625 : Int) * 1319425037769348327068703070337180720686833477361 = (593423248247732598253211558603263413200625 : Int) * 1319425037769348327068703070337180720686833477361 := rfl
  have hBridge19 : (q11EdgeS002G008082F01LogP1 * (q11EdgeS002G008082F01LogY ^ 2)) = q11EdgeS002G008082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 1 q11EdgeS002G008082F01LogP1 q11EdgeS002G008082F01LogP2 q11EdgeS002G008082F01LogP1_exact hBridge19
theorem q11EdgeS002G008082F01LogP3_exact : (q11EdgeS002G008082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F01LogP3 := by
  have hBridge1 : q11EdgeS002G008082F01LogP3 = N3.frac (457137485045191820144270553414280871659123770653403386987015625) (1515573774628232902050334296073364774626097391680451860794169885511773641) := rfl
  have hBridge2 : q11EdgeS002G008082F01LogP2 = N3.frac (593423248247732598253211558603263413200625) (1319425037769348327068703070337180720686833477361) := rfl
  have hBridge3 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt4 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge8 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge10 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge9.trans hBridge8
  have hInt11 : (1319425037769348327068703070337180720686833477361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1515573774628232902050334296073364774626097391680451860794169885511773641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (593423248247732598253211558603263413200625 : Int) * (770339696658384987225 : Int) * (1515573774628232902050334296073364774626097391680451860794169885511773641 : Int) = (457137485045191820144270553414280871659123770653403386987015625 : Int) * 1319425037769348327068703070337180720686833477361 * 1148662281860664356283481 := rfl
  have hBridge15 : (q11EdgeS002G008082F01LogP2 * (q11EdgeS002G008082F01LogY ^ 2)) = N3.frac (457137485045191820144270553414280871659123770653403386987015625) (1515573774628232902050334296073364774626097391680451860794169885511773641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1515573774628232902050334296073364774626097391680451860794169885511773641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1515573774628232902050334296073364774626097391680451860794169885511773641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (457137485045191820144270553414280871659123770653403386987015625 : Int) * 1515573774628232902050334296073364774626097391680451860794169885511773641 = (457137485045191820144270553414280871659123770653403386987015625 : Int) * 1515573774628232902050334296073364774626097391680451860794169885511773641 := rfl
  have hBridge19 : (q11EdgeS002G008082F01LogP2 * (q11EdgeS002G008082F01LogY ^ 2)) = q11EdgeS002G008082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 2 q11EdgeS002G008082F01LogP2 q11EdgeS002G008082F01LogP3 q11EdgeS002G008082F01LogP2_exact hBridge19
theorem q11EdgeS002G008082F01LogP4_exact : (q11EdgeS002G008082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F01LogP4 := by
  have hBridge1 : q11EdgeS002G008082F01LogP4 = N3.frac (352151151560890070243171299312268954699109412931370554793282791353968013506500390625) (1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321) := rfl
  have hBridge2 : q11EdgeS002G008082F01LogP3 = N3.frac (457137485045191820144270553414280871659123770653403386987015625) (1515573774628232902050334296073364774626097391680451860794169885511773641) := rfl
  have hBridge3 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt4 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge8 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge10 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge9.trans hBridge8
  have hInt11 : (1515573774628232902050334296073364774626097391680451860794169885511773641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (457137485045191820144270553414280871659123770653403386987015625 : Int) * (770339696658384987225 : Int) * (1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321 : Int) = (352151151560890070243171299312268954699109412931370554793282791353968013506500390625 : Int) * 1515573774628232902050334296073364774626097391680451860794169885511773641 * 1148662281860664356283481 := rfl
  have hBridge15 : (q11EdgeS002G008082F01LogP3 * (q11EdgeS002G008082F01LogY ^ 2)) = N3.frac (352151151560890070243171299312268954699109412931370554793282791353968013506500390625) (1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352151151560890070243171299312268954699109412931370554793282791353968013506500390625 : Int) * 1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321 = (352151151560890070243171299312268954699109412931370554793282791353968013506500390625 : Int) * 1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321 := rfl
  have hBridge19 : (q11EdgeS002G008082F01LogP3 * (q11EdgeS002G008082F01LogY ^ 2)) = q11EdgeS002G008082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 3 q11EdgeS002G008082F01LogP3 q11EdgeS002G008082F01LogP4 q11EdgeS002G008082F01LogP3_exact hBridge19
theorem q11EdgeS002G008082F01LogP5_exact : (q11EdgeS002G008082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F01LogP5 := by
  have hBridge1 : q11EdgeS002G008082F01LogP5 = N3.frac (271276011271317013622228872494817964174344563653627716594506460852963801019715975963479637136098134765625) (1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401) := rfl
  have hBridge2 : q11EdgeS002G008082F01LogP4 = N3.frac (352151151560890070243171299312268954699109412931370554793282791353968013506500390625) (1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321) := rfl
  have hBridge3 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt4 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge8 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge10 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge9.trans hBridge8
  have hInt11 : (1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (352151151560890070243171299312268954699109412931370554793282791353968013506500390625 : Int) * (770339696658384987225 : Int) * (1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401 : Int) = (271276011271317013622228872494817964174344563653627716594506460852963801019715975963479637136098134765625 : Int) * 1740882430292646259408920148606708663187890591147647029610242225443844809845111585463803299524321 * 1148662281860664356283481 := rfl
  have hBridge15 : (q11EdgeS002G008082F01LogP4 * (q11EdgeS002G008082F01LogY ^ 2)) = N3.frac (271276011271317013622228872494817964174344563653627716594506460852963801019715975963479637136098134765625) (1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (271276011271317013622228872494817964174344563653627716594506460852963801019715975963479637136098134765625 : Int) * 1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401 = (271276011271317013622228872494817964174344563653627716594506460852963801019715975963479637136098134765625 : Int) * 1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401 := rfl
  have hBridge19 : (q11EdgeS002G008082F01LogP4 * (q11EdgeS002G008082F01LogY ^ 2)) = q11EdgeS002G008082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 4 q11EdgeS002G008082F01LogP4 q11EdgeS002G008082F01LogP5 q11EdgeS002G008082F01LogP4_exact hBridge19
theorem q11EdgeS002G008082F01LogP6_exact : (q11EdgeS002G008082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F01LogP6 := by
  have hBridge1 : q11EdgeS002G008082F01LogP6 = N3.frac (208974680233442975008690656502677139290930361385814577712428145838488091910391029667803355581456095723916199794012343994140625) (2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881) := rfl
  have hBridge2 : q11EdgeS002G008082F01LogP5 = N3.frac (271276011271317013622228872494817964174344563653627716594506460852963801019715975963479637136098134765625) (1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401) := rfl
  have hBridge3 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hInt4 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge8 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge10 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge9.trans hBridge8
  have hInt11 : (1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (271276011271317013622228872494817964174344563653627716594506460852963801019715975963479637136098134765625 : Int) * (770339696658384987225 : Int) * (2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881 : Int) = (208974680233442975008690656502677139290930361385814577712428145838488091910391029667803355581456095723916199794012343994140625 : Int) * 1999685984831090006091810306257217799579380439535499785992690719964781200253271714198710733957978080290840262954730041401 * 1148662281860664356283481 := rfl
  have hBridge15 : (q11EdgeS002G008082F01LogP5 * (q11EdgeS002G008082F01LogY ^ 2)) = N3.frac (208974680233442975008690656502677139290930361385814577712428145838488091910391029667803355581456095723916199794012343994140625) (2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208974680233442975008690656502677139290930361385814577712428145838488091910391029667803355581456095723916199794012343994140625 : Int) * 2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881 = (208974680233442975008690656502677139290930361385814577712428145838488091910391029667803355581456095723916199794012343994140625 : Int) * 2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881 := rfl
  have hBridge19 : (q11EdgeS002G008082F01LogP5 * (q11EdgeS002G008082F01LogY ^ 2)) = q11EdgeS002G008082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01LogY ^ 2) 5 q11EdgeS002G008082F01LogP5 q11EdgeS002G008082F01LogP6 q11EdgeS002G008082F01LogP5_exact hBridge19
def q11EdgeS002G008082F01LogPositive : QI := ⟨((747883322033 : Rat) / 274877906944), ((1495766644067 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082F01LogPositive_exact : logPos q11EdgeS002G008082F01LogArgument q11EdgeS002G008082F01LogK = q11EdgeS002G008082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082F01LogArgument q11EdgeS002G008082F01LogK q11EdgeS002G008082F01LogDown q11EdgeS002G008082F01LogUp q11EdgeS002G008082F01LogY q11EdgeS002G008082F01LogH0 q11EdgeS002G008082F01LogP6 q11EdgeS002G008082F01LogPositive
    q11EdgeS002G008082F01LogDown_exact q11EdgeS002G008082F01LogUp_exact q11EdgeS002G008082F01LogY_exact q11EdgeS002G008082F01LogH0_exact q11EdgeS002G008082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F01LogDown = N3.frac (522000819803) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G008082F01LogUp = N3.frac (1044001639607) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082F01LogY = N3.frac (-27754994085) (1071756633691) := rfl
  have hBridge7 : q11EdgeS002G008082F01LogH0 = N3.frac (22001465072477727527316881691802080977793801253499027356885439554024315051652743149939480176088515699376441208650031131236) (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411) := rfl
  have hBridge8 : q11EdgeS002G008082F01LogP6 = N3.frac (208974680233442975008690656502677139290930361385814577712428145838488091910391029667803355581456095723916199794012343994140625) (2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (522000819803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 522000819802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1071756633691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071756633690 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27754994085 : Int) * 1 < (0 : Int) * 1071756633691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27754994084 rfl
  have hBridge16 : q11EdgeS002G008082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082F01LogY) = N3.frac (27754994085) (1071756633691) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27754994085) (1071756633691))
  have hInt18 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27754994085 : Int) * (22001465072477727527316881691802080977793801253499027356885439554024315051652743149939480176088515699376441208650031131236 : Int) * (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 : Int) = (-610650532947953423814921727276611550529357970140531089843608558844569902204798355600594540395311511672622763934431864882521038739060 : Int) * 1071756633691 * 21996545833141990067009913368829395795373184834890497645919597919612593202785988856185818073537758883199242892502030455411 := rfl
  have hBridge22 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0) = N3.frac (-610650532947953423814921727276611550529357970140531089843608558844569902204798355600594540395311511672622763934431864882521038739060) (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-610650532947953423814921727276611550529357970140531089843608558844569902204798355600594540395311511672622763934431864882521038739060 : Int) * (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 : Int) = (-1221301065895906847629843454553223101058715940281062179687217117689139804409596711201189080790623023345245527868863729765042077478120 : Int) * 1 * 23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) = N3.frac (-1221301065895906847629843454553223101058715940281062179687217117689139804409596711201189080790623023345245527868863729765042077478120) (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2461786261099354568408716414821821614033421509492138552041955784885432985556676211452002925589383819333974568049427109301111297481493977780309889839337917771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27754994085 : Int) * (208974680233442975008690656502677139290930361385814577712428145838488091910391029667803355581456095723916199794012343994140625 : Int) * (2461786261099354568408716414821821614033421509492138552041955784885432985556676211452002925589383819333974568049427109301111297481493977780309889839337917771 : Int) = (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125 : Int) * 1071756633691 * 2296963866340869697017471553341670590504595581498456660567756180551777807187499577327496435150202408539872972960993920888628172499914829622396881 := rfl
  have hBridge32 : ((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) = N3.frac (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125) (2461786261099354568408716414821821614033421509492138552041955784885432985556676211452002925589383819333974568049427109301111297481493977780309889839337917771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1071756633691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27754994085 : Int) * (-27754994085 : Int) * (1148662281860664356283481 : Int) = (770339696658384987225 : Int) * 1071756633691 * 1071756633691 := rfl
  have hBridge37 : (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) = N3.frac (770339696658384987225) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082F01LogY ^ 2) = (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogY) := pow_two q11EdgeS002G008082F01LogY
  have hBridge39 : (q11EdgeS002G008082F01LogY ^ 2) = N3.frac (770339696658384987225) (1148662281860664356283481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1148662281860664356283481 - (770339696658384987225 : Int) * 1) * (1148662281860664356283481 : Int) = (1147891942164005971296256 : Int) * 1 * 1148662281860664356283481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2)) = N3.frac (1147891942164005971296256) (1148662281860664356283481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2461786261099354568408716414821821614033421509492138552041955784885432985556676211452002925589383819333974568049427109301111297481493977780309889839337917771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1148662281860664356283481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2460135286995337547956371418592173165903515669490792784531628029378351354192483427592854597022872720131501516450722239778389924420406784784448962735212855296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1147891942164005971296256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125 : Int) * 1148662281860664356283481 * (2460135286995337547956371418592173165903515669490792784531628029378351354192483427592854597022872720131501516450722239778389924420406784784448962735212855296 : Int) = (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125 : Int) * 2461786261099354568408716414821821614033421509492138552041955784885432985556676211452002925589383819333974568049427109301111297481493977780309889839337917771 * (1147891942164005971296256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))) = N3.frac (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125) (2460135286995337547956371418592173165903515669490792784531628029378351354192483427592854597022872720131501516450722239778389924420406784784448962735212855296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2460135286995337547956371418592173165903515669490792784531628029378351354192483427592854597022872720131501516450722239778389924420406784784448962735212855296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125 : Int) * (1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648 : Int) = (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125 : Int) * 1 * 2460135286995337547956371418592173165903515669490792784531628029378351354192483427592854597022872720131501516450722239778389924420406784784448962735212855296 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2)))) = N3.frac (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125) (1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS002G008082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS002G008082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G008082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1044001639607 : Int) * 549755813888 - (522000819803 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G008082F01LogUp - q11EdgeS002G008082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1044001639606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (522000819803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1044001639606 : Int) = (1 : Int) * 1099511627776 * (522000819803 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082F01LogUp - q11EdgeS002G008082F01LogDown) / q11EdgeS002G008082F01LogDown) = N3.frac (1) (1044001639606) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1221301065895906847629843454553223101058715940281062179687217117689139804409596711201189080790623023345245527868863729765042077478120 : Int) * 1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648 - (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125 : Int) * 23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001) * (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) = (-700960826249111574430966029277847393709548294471327273709598013565869215667005864432385237365509349403620495344973414162082852001097924189202245316804193735 : Int) * 23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 * 1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) = N3.frac (-700960826249111574430966029277847393709548294471327273709598013565869215667005864432385237365509349403620495344973414162082852001097924189202245316804193735) (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-700960826249111574430966029277847393709548294471327273709598013565869215667005864432385237365509349403620495344973414162082852001097924189202245316804193735 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128) * (6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 : Int) = (17554391674633784686819510355265767930356718258066574171509295534662598495592430925536064412678217575500450845584044450928906982059690511350577148342411972939608795147726477 : Int) * 13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) + ((q11EdgeS002G008082F01LogK : Rat) * L2.lo)) = N3.frac (17554391674633784686819510355265767930356718258066574171509295534662598495592430925536064412678217575500450845584044450928906982059690511350577148342411972939608795147726477) (6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1221301065895906847629843454553223101058715940281062179687217117689139804409596711201189080790623023345245527868863729765042077478120 : Int) * 1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648 + (5800091013793976190551011994826570787684493274410196007315216018734754356315839378466941649106465672504487918318490825974358321533203125 : Int) * 23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001) * (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) = (-700960826249111574303364026974379917517426030585142716380539161528844903506071112020220641526560883077347779064631169366984117798091126017766362243073724985 : Int) * 23574943914958052255839104266102130526934634051731771401594548328368239717868899539206351900469775147838052218907833945273653035852001 * 1230067643497668773978185709296086582951757834745396392265814014689175677096241713796427298511436360065750758225361119889194962210203392392224481367606427648 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) = N3.frac (-700960826249111574303364026974379917517426030585142716380539161528844903506071112020220641526560883077347779064631169366984117798091126017766362243073724985) (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1044001639606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-700960826249111574303364026974379917517426030585142716380539161528844903506071112020220641526560883077347779064631169366984117798091126017766362243073724985 : Int) * 1044001639606 + (1 : Int) * 13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128) * (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) = (-700960826236151111824032309899091856351238160887976956331653922446093330088825280515153737163501586922725682258687105445761797205048054842158623389805335097 : Int) * 13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 * 1044001639606 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) + ((q11EdgeS002G008082F01LogUp - q11EdgeS002G008082F01LogDown) / q11EdgeS002G008082F01LogDown)) = N3.frac (-700960826236151111824032309899091856351238160887976956331653922446093330088825280515153737163501586922725682258687105445761797205048054842158623389805335097) (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-700960826236151111824032309899091856351238160887976956331653922446093330088825280515153737163501586922725682258687105445761797205048054842158623389805335097 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128) * (6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 : Int) = (17554391674639964717003806341294750552223588329855542318323556702116637748273150492150003330789180632965020707101373432595097171496586720410372623474518662346603556223783283 : Int) * 13530744078474356513760042802256952412469336182199360314923954161580932448058658851760700283625799960723258340478972318781144584312237316314469295043670704128 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) + ((q11EdgeS002G008082F01LogUp - q11EdgeS002G008082F01LogDown) / q11EdgeS002G008082F01LogDown)) + ((q11EdgeS002G008082F01LogK : Rat) * L2.hi)) = N3.frac (17554391674639964717003806341294750552223588329855542318323556702116637748273150492150003330789180632965020707101373432595097171496586720410372623474518662346603556223783283) (6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2991533288132 : Int) * 6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 ≤ (17554391674633784686819510355265767930356718258066574171509295534662598495592430925536064412678217575500450845584044450928906982059690511350577148342411972939608795147726477 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1145555291653086120329130420332166738550183210368431283075813578718093516063486109992947744887352218963375800463662465192025994470659712490082862758082097522869111883825152 rfl
  have hInt115 : (17554391674633784686819510355265767930356718258066574171509295534662598495592430925536064412678217575500450845584044450928906982059690511350577148342411972939608795147726477 : Int) * 1099511627776 < ((2991533288132 : Int)+1) * 6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5306406263100387406511099950311903129761382275680915790919754773781359288529914297684082953710460414895904948132038904466036265352298907731278915045181902477130888116174847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) + ((q11EdgeS002G008082F01LogK : Rat) * L2.lo))) = N3.frac (2991533288132) 1099511627776 := root129_rdn_cert (2991533288132 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2991533288134 : Int)-1) * 6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 < (17554391674639964717003806341294750552223588329855542318323556702116637748273150492150003330789180632965020707101373432595097171496586720410372623474518662346603556223783283 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1488608784539705464798536931746701469224961187481529167257057607395183010135330125537275350160575469693384915361196947697515391147022472410675794938084008562293216387268607 rfl
  have hInt119 : (17554391674639964717003806341294750552223588329855542318323556702116637748273150492150003330789180632965020707101373432595097171496586720410372623474518662346603556223783283 : Int) * 1099511627776 ≤ (2991533288134 : Int) * 6451961554753473526840230370644069868311565486049347073995568352499452804593400407677030698597812633859280748595701369658062259822958620221361777803264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4963352770213768062041693438897368399086604298567817906738510745104269794458070282139755348437237164165895833234504421960546868675936147810685982865179991437706783612731392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) + ((q11EdgeS002G008082F01LogUp - q11EdgeS002G008082F01LogDown) / q11EdgeS002G008082F01LogDown)) + ((q11EdgeS002G008082F01LogK : Rat) * L2.hi))) = N3.frac (2991533288134) 1099511627776 := root129_rup_cert (2991533288134 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082F01LogPositive.lo = N3.frac (747883322033) (274877906944) := rfl
  have hBridge122 : q11EdgeS002G008082F01LogPositive.hi = N3.frac (1495766644067) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2991533288132 : Int) * 274877906944 = (747883322033 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) + ((q11EdgeS002G008082F01LogK : Rat) * L2.lo))) = q11EdgeS002G008082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2991533288134 : Int) * 549755813888 = (1495766644067 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082F01LogY * q11EdgeS002G008082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082F01LogY) * q11EdgeS002G008082F01LogP6) / ((1 : Rat) - (q11EdgeS002G008082F01LogY ^ 2))))) + ((q11EdgeS002G008082F01LogUp - q11EdgeS002G008082F01LogDown) / q11EdgeS002G008082F01LogDown)) + ((q11EdgeS002G008082F01LogK : Rat) * L2.hi))) = q11EdgeS002G008082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082F01LogValue : QI := ⟨((747883322033 : Rat) / 274877906944), ((1495766644067 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082F01LogValue_exact : logI q11EdgeS002G008082F01LogArgument = q11EdgeS002G008082F01LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082F01LogArgument q11EdgeS002G008082F01LogK q11EdgeS002G008082F01LogPositive q11EdgeS002G008082F01LogValue q11EdgeS002G008082F01LogK_exact q11EdgeS002G008082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F01LogArgument = N3.frac (383324392282298366624124612814572820424878201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (383324392282298366624124612814572820424878201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383324392282298366624124612814572820424878200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F01LogPositive.lo = N3.frac (747883322033) (274877906944) := rfl
  have hBridge10 : q11EdgeS002G008082F01LogPositive.hi = N3.frac (1495766644067) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G008082F01LogValue.lo = N3.frac (747883322033) (274877906944) := rfl
  have hBridge12 : q11EdgeS002G008082F01LogValue.hi = N3.frac (1495766644067) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (747883322033 : Int) * 274877906944 = (747883322033 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS002G008082F01LogPositive.lo = q11EdgeS002G008082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1495766644067 : Int) * 549755813888 = (1495766644067 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G008082F01LogPositive.hi = q11EdgeS002G008082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082F01AtanMagnitude : Rat := ((19563191859602531034101 : Rat) / 778406414850000000000)
def q11EdgeS002G008082F01AtanReduced : Rat := ((778406414850000000000 : Rat) / 19563191859602531034101)
def q11EdgeS002G008082F01AtanRatio : Rat := ((778406414850000000000 : Rat) / 19563191859602531034101)
def q11EdgeS002G008082F01AtanDown : Rat := ((43748837633 : Rat) / 1099511627776)
def q11EdgeS002G008082F01AtanUp : Rat := ((21874418817 : Rat) / 549755813888)
def q11EdgeS002G008082F01AtanIndex : Nat := 0
theorem q11EdgeS002G008082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082F01AtanArgument = q11EdgeS002G008082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082F01AtanArgument = N3.frac (19563191859602531034101) (778406414850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (0 : Int) * 778406414850000000000 ≤ (19563191859602531034101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19563191859602531034101 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082F01AtanMagnitude = N3.frac (19563191859602531034101) (778406414850000000000) := rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19563191859602531034101 : Int) * 778406414850000000000 = (19563191859602531034101 : Int) * 778406414850000000000 := rfl
  have hBridge11 : q11EdgeS002G008082F01AtanArgument = q11EdgeS002G008082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082F01AtanMagnitude = q11EdgeS002G008082F01AtanReduced := by
  have hBridge1 : q11EdgeS002G008082F01AtanMagnitude = N3.frac (19563191859602531034101) (778406414850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (1 : Int) * 778406414850000000000 < (19563191859602531034101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18784785444752531034100 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 778406414850000000000 * (19563191859602531034101 : Int) = (778406414850000000000 : Int) * 1 * (19563191859602531034101 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082F01AtanMagnitude) = N3.frac (778406414850000000000) (19563191859602531034101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082F01AtanReduced = N3.frac (778406414850000000000) (19563191859602531034101) := rfl
  have hInt14 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (778406414850000000000 : Int) * 19563191859602531034101 = (778406414850000000000 : Int) * 19563191859602531034101 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082F01AtanMagnitude) = q11EdgeS002G008082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082F01AtanIndex_exact : atIdx q11EdgeS002G008082F01AtanReduced = q11EdgeS002G008082F01AtanIndex := by
  have hBridge1 : q11EdgeS002G008082F01AtanReduced = N3.frac (778406414850000000000) (19563191859602531034101) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19563191859602531034101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19563191859602531034100 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (778406414850000000000 : Int) * 8 < (1 : Int) * 19563191859602531034101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13335940540802531034100 rfl
  have hBridge13 : q11EdgeS002G008082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082F01AtanIndex]
theorem q11EdgeS002G008082F01AtanRatio_exact : (q11EdgeS002G008082F01AtanReduced - (q11EdgeS002G008082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082F01AtanReduced * ((q11EdgeS002G008082F01AtanIndex : Rat) / 4)) = q11EdgeS002G008082F01AtanRatio := by
  have hBridge1 : q11EdgeS002G008082F01AtanReduced = N3.frac (778406414850000000000) (19563191859602531034101) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((778406414850000000000 : Int) * 1 - (0 : Int) * 19563191859602531034101) * (19563191859602531034101 : Int) = (778406414850000000000 : Int) * 19563191859602531034101 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082F01AtanReduced - ((q11EdgeS002G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (778406414850000000000) (19563191859602531034101) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778406414850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19563191859602531034101 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082F01AtanReduced * ((q11EdgeS002G008082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082F01AtanReduced * ((q11EdgeS002G008082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (778406414850000000000 : Int) * 1 * (19563191859602531034101 : Int) = (778406414850000000000 : Int) * 19563191859602531034101 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F01AtanReduced - ((q11EdgeS002G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F01AtanReduced * ((q11EdgeS002G008082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (778406414850000000000) (19563191859602531034101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082F01AtanRatio = N3.frac (778406414850000000000) (19563191859602531034101) := rfl
  have hInt35 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19563191859602531034101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (778406414850000000000 : Int) * 19563191859602531034101 = (778406414850000000000 : Int) * 19563191859602531034101 := rfl
  have hBridge38 : ((q11EdgeS002G008082F01AtanReduced - ((q11EdgeS002G008082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082F01AtanReduced * ((q11EdgeS002G008082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082F01AtanDown_exact : rdn q11EdgeS002G008082F01AtanRatio = q11EdgeS002G008082F01AtanDown := by
  have hBridge1 : q11EdgeS002G008082F01AtanRatio = N3.frac (778406414850000000000) (19563191859602531034101) := rfl
  have hInt2 : 0 < (19563191859602531034101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (43748837633 : Int) * 19563191859602531034101 ≤ (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14025376746871764877067 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 < ((43748837633 : Int)+1) * 19563191859602531034101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5537815112730766157033 rfl
  have hBridge5 : (rdn q11EdgeS002G008082F01AtanRatio) = N3.frac (43748837633) 1099511627776 := root129_rdn_cert (43748837633 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43748837633 : Int) * 1099511627776 = (43748837633 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082F01AtanRatio) = q11EdgeS002G008082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082F01AtanUp_exact : rup q11EdgeS002G008082F01AtanRatio = q11EdgeS002G008082F01AtanUp := by
  have hBridge1 : q11EdgeS002G008082F01AtanRatio = N3.frac (778406414850000000000) (19563191859602531034101) := rfl
  have hInt2 : 0 < (19563191859602531034101 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((43748837634 : Int)-1) * 19563191859602531034101 < (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14025376746871764877066 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 ≤ (43748837634 : Int) * 19563191859602531034101 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5537815112730766157034 rfl
  have hBridge5 : (rup q11EdgeS002G008082F01AtanRatio) = N3.frac (43748837634) 1099511627776 := root129_rup_cert (43748837634 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082F01AtanUp = N3.frac (21874418817) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (43748837634 : Int) * 549755813888 = (21874418817 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082F01AtanRatio) = q11EdgeS002G008082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082F01AtanH0 : Rat := ((8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G008082F01AtanH1 : Rat := ((2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G008082F01AtanH2 : Rat := ((1223042076557890130139483078550773230090056299518461924631624121729247087813 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G008082F01AtanH3 : Rat := ((144510727460367309979254564186814778987750083910719 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G008082F01AtanH4 : Rat := ((13280958368612773548383735 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082F01AtanP1 : Rat := ((1913960794238597042689 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082F01AtanP2 : Rat := ((3663245921882441206599109218911936488350721 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082F01AtanP3 : Rat := ((7011309074137418790044439104131870108135422472075147729640928769 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082F01AtanP4 : Rat := ((13419370684188336542971712739929386558007351782654583018053613294877800698138701219841 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082F01AtanP5 : Rat := ((25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082F01AtanP6 : Rat := ((49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082F01AtanH6_exact : hsum (-q11EdgeS002G008082F01AtanDown ^ 2) 6 0 = q11EdgeS002G008082F01AtanH6 := by
  have hBridge1 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge8 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (-1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082F01AtanH5_exact : hsum (-q11EdgeS002G008082F01AtanDown ^ 2) 5 1 = q11EdgeS002G008082F01AtanH5 := by
  have hBridge1 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge8 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (-1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1913960794238597042689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH6)) = q11EdgeS002G008082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F01AtanDown ^ 2) 5 0 q11EdgeS002G008082F01AtanH6 q11EdgeS002G008082F01AtanH5 q11EdgeS002G008082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_894db57ee828329a : q11EdgeS002G008082F01AtanH4 = N3.frac (13280958368612773548383735) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanH4_exact : hsum (-q11EdgeS002G008082F01AtanDown ^ 2) 4 2 = q11EdgeS002G008082F01AtanH4 := by
  have hBridge1 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge8 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (-1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F01AtanH4 = N3.frac (13280958368612773548383735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_894db57ee828329a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1913960794238597042689 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1913960794238597042689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH5) = N3.frac (-1913960794238597042689) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1913960794238597042689 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280958368612773548383735 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH5)) = N3.frac (13280958368612773548383735) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280958368612773548383735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280958368612773548383735 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH5)) = q11EdgeS002G008082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F01AtanDown ^ 2) 4 1 q11EdgeS002G008082F01AtanH5 q11EdgeS002G008082F01AtanH4 q11EdgeS002G008082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a987fd97ef996ac : q11EdgeS002G008082F01AtanH3 = N3.frac (144510727460367309979254564186814778987750083910719) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanH3_exact : hsum (-q11EdgeS002G008082F01AtanDown ^ 2) 3 3 = q11EdgeS002G008082F01AtanH3 := by
  have hBridge1 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge8 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (-1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F01AtanH3 = N3.frac (144510727460367309979254564186814778987750083910719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a987fd97ef996ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F01AtanH4 = N3.frac (13280958368612773548383735) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_894db57ee828329a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1913960794238597042689 : Int) * (13280958368612773548383735 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-25419233627439846130033464585319994026748263415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH4) = N3.frac (-25419233627439846130033464585319994026748263415) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-25419233627439846130033464585319994026748263415 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144510727460367309979254564186814778987750083910719 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH4)) = N3.frac (144510727460367309979254564186814778987750083910719) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144510727460367309979254564186814778987750083910719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144510727460367309979254564186814778987750083910719 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH4)) = q11EdgeS002G008082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F01AtanDown ^ 2) 3 2 q11EdgeS002G008082F01AtanH4 q11EdgeS002G008082F01AtanH3 q11EdgeS002G008082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_20d56baf8e0fd453 : q11EdgeS002G008082F01AtanH2 = N3.frac (1223042076557890130139483078550773230090056299518461924631624121729247087813) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanH2_exact : hsum (-q11EdgeS002G008082F01AtanDown ^ 2) 2 4 = q11EdgeS002G008082F01AtanH2 := by
  have hBridge1 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge8 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (-1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F01AtanH2 = N3.frac (1223042076557890130139483078550773230090056299518461924631624121729247087813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_20d56baf8e0fd453
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F01AtanH3 = N3.frac (144510727460367309979254564186814778987750083910719) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2a987fd97ef996ac
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1913960794238597042689 : Int) * (144510727460367309979254564186814778987750083910719 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-276587866706042052348417892813860275678008203268402669329795153307683391 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH3) = N3.frac (-276587866706042052348417892813860275678008203268402669329795153307683391) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-276587866706042052348417892813860275678008203268402669329795153307683391 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223042076557890130139483078550773230090056299518461924631624121729247087813 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH3)) = N3.frac (1223042076557890130139483078550773230090056299518461924631624121729247087813) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223042076557890130139483078550773230090056299518461924631624121729247087813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223042076557890130139483078550773230090056299518461924631624121729247087813 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH3)) = q11EdgeS002G008082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F01AtanDown ^ 2) 2 3 q11EdgeS002G008082F01AtanH3 q11EdgeS002G008082F01AtanH2 q11EdgeS002G008082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_db755388022ce163 : q11EdgeS002G008082F01AtanH1 = N3.frac (2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanH1_exact : hsum (-q11EdgeS002G008082F01AtanDown ^ 2) 1 5 = q11EdgeS002G008082F01AtanH1 := by
  have hBridge1 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge8 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (-1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F01AtanH1 = N3.frac (2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db755388022ce163
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F01AtanH2 = N3.frac (1223042076557890130139483078550773230090056299518461924631624121729247087813) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_20d56baf8e0fd453
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1913960794238597042689 : Int) * (1223042076557890130139483078550773230090056299518461924631624121729247087813 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2340854584235962402997454481333264310394480827164812785137331291509415130384392503432747292649157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH2) = N3.frac (-2340854584235962402997454481333264310394480827164812785137331291509415130384392503432747292649157) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2340854584235962402997454481333264310394480827164812785137331291509415130384392503432747292649157 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH2)) = N3.frac (2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH2)) = q11EdgeS002G008082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F01AtanDown ^ 2) 1 4 q11EdgeS002G008082F01AtanH2 q11EdgeS002G008082F01AtanH1 q11EdgeS002G008082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c5771eb8758c5fcc : q11EdgeS002G008082F01AtanH0 = N3.frac (8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanH0_exact : hsum (-q11EdgeS002G008082F01AtanDown ^ 2) 0 6 = q11EdgeS002G008082F01AtanH0 := by
  have hBridge1 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge8 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (-1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082F01AtanH0 = N3.frac (8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5771eb8758c5fcc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082F01AtanH1 = N3.frac (2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_db755388022ce163
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1913960794238597042689 : Int) * (2464724171904415182763252616144499428055729242494769136503695725743154368146255442773088463119096123 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4717385433637242873767698015007846865488809477842655791691857919699345931803181614402910888378494116714602041750525394747 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH1) = N3.frac (-4717385433637242873767698015007846865488809477842655791691857919699345931803181614402910888378494116714602041750525394747) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4717385433637242873767698015007846865488809477842655791691857919699345931803181614402910888378494116714602041750525394747 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH1)) = N3.frac (8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082F01AtanDown ^ 2)) * q11EdgeS002G008082F01AtanH1)) = q11EdgeS002G008082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082F01AtanDown ^ 2) 0 5 q11EdgeS002G008082F01AtanH1 q11EdgeS002G008082F01AtanH0 q11EdgeS002G008082F01AtanH1_exact hBridge33
theorem q11EdgeS002G008082F01AtanP0_exact : (q11EdgeS002G008082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082F01AtanP0 := by
  have hBridge1 : q11EdgeS002G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4fd10b4fa2db9662 : q11EdgeS002G008082F01AtanP1 = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanP1_exact : (q11EdgeS002G008082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082F01AtanP1 := by
  have hBridge1 : q11EdgeS002G008082F01AtanP1 = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fd10b4fa2db9662
  have hBridge2 : q11EdgeS002G008082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge10 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1913960794238597042689 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F01AtanP0 * (q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1913960794238597042689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1913960794238597042689 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F01AtanP0 * (q11EdgeS002G008082F01AtanDown ^ 2)) = q11EdgeS002G008082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01AtanDown ^ 2) 0 q11EdgeS002G008082F01AtanP0 q11EdgeS002G008082F01AtanP1 q11EdgeS002G008082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f9425520d07dff10 : q11EdgeS002G008082F01AtanP2 = N3.frac (3663245921882441206599109218911936488350721) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanP2_exact : (q11EdgeS002G008082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082F01AtanP2 := by
  have hBridge1 : q11EdgeS002G008082F01AtanP2 = N3.frac (3663245921882441206599109218911936488350721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9425520d07dff10
  have hBridge2 : q11EdgeS002G008082F01AtanP1 = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4fd10b4fa2db9662
  have hBridge3 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge10 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1913960794238597042689 : Int) * (1913960794238597042689 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3663245921882441206599109218911936488350721 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F01AtanP1 * (q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (3663245921882441206599109218911936488350721) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3663245921882441206599109218911936488350721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3663245921882441206599109218911936488350721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F01AtanP1 * (q11EdgeS002G008082F01AtanDown ^ 2)) = q11EdgeS002G008082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01AtanDown ^ 2) 1 q11EdgeS002G008082F01AtanP1 q11EdgeS002G008082F01AtanP2 q11EdgeS002G008082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_31d43fdd09ba3d46 : q11EdgeS002G008082F01AtanP3 = N3.frac (7011309074137418790044439104131870108135422472075147729640928769) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanP3_exact : (q11EdgeS002G008082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082F01AtanP3 := by
  have hBridge1 : q11EdgeS002G008082F01AtanP3 = N3.frac (7011309074137418790044439104131870108135422472075147729640928769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31d43fdd09ba3d46
  have hBridge2 : q11EdgeS002G008082F01AtanP2 = N3.frac (3663245921882441206599109218911936488350721) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9425520d07dff10
  have hBridge3 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge10 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3663245921882441206599109218911936488350721 : Int) * (1913960794238597042689 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7011309074137418790044439104131870108135422472075147729640928769 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F01AtanP2 * (q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (7011309074137418790044439104131870108135422472075147729640928769) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7011309074137418790044439104131870108135422472075147729640928769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7011309074137418790044439104131870108135422472075147729640928769 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F01AtanP2 * (q11EdgeS002G008082F01AtanDown ^ 2)) = q11EdgeS002G008082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01AtanDown ^ 2) 2 q11EdgeS002G008082F01AtanP2 q11EdgeS002G008082F01AtanP3 q11EdgeS002G008082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d066fa5171400dff : q11EdgeS002G008082F01AtanP4 = N3.frac (13419370684188336542971712739929386558007351782654583018053613294877800698138701219841) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanP4_exact : (q11EdgeS002G008082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082F01AtanP4 := by
  have hBridge1 : q11EdgeS002G008082F01AtanP4 = N3.frac (13419370684188336542971712739929386558007351782654583018053613294877800698138701219841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d066fa5171400dff
  have hBridge2 : q11EdgeS002G008082F01AtanP3 = N3.frac (7011309074137418790044439104131870108135422472075147729640928769) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_31d43fdd09ba3d46
  have hBridge3 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge10 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7011309074137418790044439104131870108135422472075147729640928769 : Int) * (1913960794238597042689 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13419370684188336542971712739929386558007351782654583018053613294877800698138701219841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F01AtanP3 * (q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (13419370684188336542971712739929386558007351782654583018053613294877800698138701219841) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13419370684188336542971712739929386558007351782654583018053613294877800698138701219841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13419370684188336542971712739929386558007351782654583018053613294877800698138701219841 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F01AtanP3 * (q11EdgeS002G008082F01AtanDown ^ 2)) = q11EdgeS002G008082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01AtanDown ^ 2) 3 q11EdgeS002G008082F01AtanP3 q11EdgeS002G008082F01AtanP4 q11EdgeS002G008082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02697546ad4259b4 : q11EdgeS002G008082F01AtanP5 = N3.frac (25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanP5_exact : (q11EdgeS002G008082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082F01AtanP5 := by
  have hBridge1 : q11EdgeS002G008082F01AtanP5 = N3.frac (25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02697546ad4259b4
  have hBridge2 : q11EdgeS002G008082F01AtanP4 = N3.frac (13419370684188336542971712739929386558007351782654583018053613294877800698138701219841) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d066fa5171400dff
  have hBridge3 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge10 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13419370684188336542971712739929386558007351782654583018053613294877800698138701219841 : Int) * (1913960794238597042689 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F01AtanP4 * (q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F01AtanP4 * (q11EdgeS002G008082F01AtanDown ^ 2)) = q11EdgeS002G008082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01AtanDown ^ 2) 4 q11EdgeS002G008082F01AtanP4 q11EdgeS002G008082F01AtanP5 q11EdgeS002G008082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_969a9ca89aa9b3c4 : q11EdgeS002G008082F01AtanP6 = N3.frac (49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanP6_exact : (q11EdgeS002G008082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082F01AtanP6 := by
  have hBridge1 : q11EdgeS002G008082F01AtanP6 = N3.frac (49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_969a9ca89aa9b3c4
  have hBridge2 : q11EdgeS002G008082F01AtanP5 = N3.frac (25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_02697546ad4259b4
  have hBridge3 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (43748837633 : Int) * (43748837633 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1913960794238597042689 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082F01AtanDown ^ 2) = (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanDown) := pow_two q11EdgeS002G008082F01AtanDown
  have hBridge10 : (q11EdgeS002G008082F01AtanDown ^ 2) = N3.frac (1913960794238597042689) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25684149372891254015320154106714484628025055075193344029034685830533303986191959467067882611547419450792449 : Int) * (1913960794238597042689 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082F01AtanP5 * (q11EdgeS002G008082F01AtanDown ^ 2)) = N3.frac (49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082F01AtanP5 * (q11EdgeS002G008082F01AtanDown ^ 2)) = q11EdgeS002G008082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082F01AtanDown ^ 2) 5 q11EdgeS002G008082F01AtanP5 q11EdgeS002G008082F01AtanP6 q11EdgeS002G008082F01AtanP5_exact hBridge19
def q11EdgeS002G008082F01AtanSeries : QI := ⟨((6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Rat) / (45045 * 2 ^ 520)), ((6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G008082F01AtanShifted : QI := ⟨((6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Rat) / (45045 * 2 ^ 520)), ((6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G008082F01AtanPositive : QI := ⟨((4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G008082F01AtanValue : QI := ⟨((841691527115 : Rat) / 549755813888), ((210422881779 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_a8c10ccd9513ab46 : q11EdgeS002G008082F01AtanSeries.lo = N3.frac (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_682983c3a447c8ba : q11EdgeS002G008082F01AtanSeries.hi = N3.frac (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanSeries_exact : atser q11EdgeS002G008082F01AtanRatio = q11EdgeS002G008082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082F01AtanRatio q11EdgeS002G008082F01AtanDown q11EdgeS002G008082F01AtanUp q11EdgeS002G008082F01AtanH0 q11EdgeS002G008082F01AtanP6 q11EdgeS002G008082F01AtanSeries
    q11EdgeS002G008082F01AtanDown_exact q11EdgeS002G008082F01AtanUp_exact q11EdgeS002G008082F01AtanH0_exact q11EdgeS002G008082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F01AtanDown = N3.frac (43748837633) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082F01AtanUp = N3.frac (21874418817) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082F01AtanH0 = N3.frac (8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c5771eb8758c5fcc
  have hBridge7 : q11EdgeS002G008082F01AtanP6 = N3.frac (49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_969a9ca89aa9b3c4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (43748837633 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43748837633 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (43748837633 : Int) * (8942778442137501020283992232975428297686941762675416816166542812493644664356551557777318238227299091808689888843819539153093 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (391236162052966217596776215749475121074139604639613629971067890990727624265331556520993113974375721715666734245477079113961551986748869 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanH0) = N3.frac (391236162052966217596776215749475121074139604639613629971067890990727624265331556520993113974375721715666734245477079113961551986748869) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (43748837633 : Int) * (49158454933081708695172237431937701199357443613938310792863868755972324131424785928834718274608645777817980060293020888931855361 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2150625263156539554027294506379167378341958164596139894555292889277254907467350712552373182689151550751769802685790921272957066989829600513 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanP6) = N3.frac (2150625263156539554027294506379167378341958164596139894555292889277254907467350712552373182689151550751769802685790921272957066989829600513) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2150625263156539554027294506379167378341958164596139894555292889277254907467350712552373182689151550751769802685790921272957066989829600513 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2150625263156539554027294506379167378341958164596139894555292889277254907467350712552373182689151550751769802685790921272957066989829600513 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanP6) / (13 : Rat)) = N3.frac (2150625263156539554027294506379167378341958164596139894555292889277254907467350712552373182689151550751769802685790921272957066989829600513) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((391236162052966217596776215749475121074139604639613629971067890990727624265331556520993113974375721715666734245477079113961551986748869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2150625263156539554027294506379167378341958164596139894555292889277254907467350712552373182689151550751769802685790921272957066989829600513 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanH0) - ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanP6) / (13 : Rat))) = N3.frac (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((391236162052966217596776215749475121074139604639613629971067890990727624265331556520993113974375721715666734245477079113961551986748869 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2150625263156539554027294506379167378341958164596139894555292889277254907467350712552373182689151550751769802685790921272957066989829600513 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6148681472345932857461352876927165307990761852896316256667046326478167878503686194446476446216945057322597595142300693260492199943105650066537060170841044871817 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanH0) + ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanP6) / (13 : Rat))) = N3.frac (6148681472345932857461352876927165307990761852896316256667046326478167878503686194446476446216945057322597595142300693260492199943105650066537060170841044871817) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21874418817 : Int) * 1099511627776 - (43748837633 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G008082F01AtanUp - q11EdgeS002G008082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6148681472345932857461352876927165307990761852896316256667046326478167878503686194446476446216945057322597595142300693260492199943105650066537060170841044871817 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanH0) + ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F01AtanUp - q11EdgeS002G008082F01AtanDown)) = N3.frac (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082F01AtanSeries.lo = N3.frac (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8c10ccd9513ab46
  have hBridge52 : q11EdgeS002G008082F01AtanSeries.hi = N3.frac (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_682983c3a447c8ba
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanH0) - ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanP6) / (13 : Rat))) = q11EdgeS002G008082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanH0) + ((q11EdgeS002G008082F01AtanDown * q11EdgeS002G008082F01AtanP6) / (13 : Rat))) + (q11EdgeS002G008082F01AtanUp - q11EdgeS002G008082F01AtanDown)) = q11EdgeS002G008082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2a4d05d20188c582 : q11EdgeS002G008082F01AtanShifted.lo = N3.frac (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d1674f4c802372e1 : q11EdgeS002G008082F01AtanShifted.hi = N3.frac (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanShifted_exact : atanS q11EdgeS002G008082F01AtanReduced = q11EdgeS002G008082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082F01AtanReduced q11EdgeS002G008082F01AtanRatio q11EdgeS002G008082F01AtanIndex q11EdgeS002G008082F01AtanSeries q11EdgeS002G008082F01AtanShifted
    q11EdgeS002G008082F01AtanIndex_exact q11EdgeS002G008082F01AtanRatio_exact q11EdgeS002G008082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F01AtanSeries.lo = N3.frac (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a8c10ccd9513ab46
  have hBridge5 : q11EdgeS002G008082F01AtanSeries.hi = N3.frac (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_682983c3a447c8ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082F01AtanSeries.lo) = N3.frac (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082F01AtanSeries.hi) = N3.frac (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082F01AtanShifted.lo = N3.frac (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a4d05d20188c582
  have hBridge17 : q11EdgeS002G008082F01AtanShifted.hi = N3.frac (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1674f4c802372e1
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082F01AtanSeries.lo) = q11EdgeS002G008082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082F01AtanSeries.hi) = q11EdgeS002G008082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7e0bfc15e26f8524 : q11EdgeS002G008082F01AtanPositive.lo = N3.frac (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ee42a6e3aac7fbf6 : q11EdgeS002G008082F01AtanPositive.hi = N3.frac (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082F01AtanPositive_exact : atanP q11EdgeS002G008082F01AtanMagnitude = q11EdgeS002G008082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082F01AtanMagnitude q11EdgeS002G008082F01AtanReduced q11EdgeS002G008082F01AtanShifted q11EdgeS002G008082F01AtanPositive
    q11EdgeS002G008082F01AtanReduced_exact q11EdgeS002G008082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F01AtanMagnitude = N3.frac (19563191859602531034101) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (1 : Int) * 778406414850000000000 < (19563191859602531034101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18784785444752531034100 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082F01AtanShifted.lo = N3.frac (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2a4d05d20188c582
  have hBridge24 : q11EdgeS002G008082F01AtanShifted.hi = N3.frac (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d1674f4c802372e1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6148681472486552020910336746989749355206795029138761860003389951968618603750011064421612788575264245735092590983195097372855961271431104131010600982462885849737 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F01AtanShifted.hi) = N3.frac (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6148681472345932842557519803252346198581610923688686324757276245826918409235506471755099937468204619334651439106480446550727467330574565644944585931321913316727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F01AtanShifted.lo) = N3.frac (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082F01AtanPositive.lo = N3.frac (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e0bfc15e26f8524
  have hBridge46 : q11EdgeS002G008082F01AtanPositive.hi = N3.frac (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee42a6e3aac7fbf6
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082F01AtanShifted.hi) = q11EdgeS002G008082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082F01AtanShifted.lo) = q11EdgeS002G008082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082F01AtanValue_exact : atanI q11EdgeS002G008082F01AtanArgument = q11EdgeS002G008082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082F01AtanArgument q11EdgeS002G008082F01AtanMagnitude q11EdgeS002G008082F01AtanPositive q11EdgeS002G008082F01AtanValue
    q11EdgeS002G008082F01AtanMagnitude_exact q11EdgeS002G008082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F01AtanArgument = N3.frac (19563191859602531034101) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (0 : Int) * 778406414850000000000 ≤ (19563191859602531034101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19563191859602531034101 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082F01AtanPositive.lo = N3.frac (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e0bfc15e26f8524
  have hBridge10 : q11EdgeS002G008082F01AtanPositive.hi = N3.frac (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ee42a6e3aac7fbf6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1683383054230 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2460804271357540407405168726053899414418041072051109616106649584635760641149798701599930046299497811783656485114545963481386851803156486945326146532701517760112748749737951232 rfl
  have hInt13 : (4514997803690631642675838828512880919809829223516007926247291611819496983469271967629158079406324511508747936324921664540675146809150873424625050489044543282551792753802249307 : Int) * 1099511627776 < ((1683383054230 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 488193327296093803289713871818084661813931747229087452738847608882046296031172604894407979876909243393577328615972904490816974619031663656417523972567320639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G008082F01AtanPositive.lo) = N3.frac (1683383054230) 1099511627776 := root129_rdn_cert (1683383054230 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1683383054232 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2460804600125859538653973660506152875611640568318331593398727633424659840630472888062088805854165398455962598218766242318690637038264799866465662682213639865878453218101428223 rfl
  have hInt17 : (4514997803693313740666368441440105297311385303555730920649716767247030861317514510066979369095339483596037611072592843394559066998196391853652062645049621847850893491582499749 : Int) * 1099511627776 ≤ (1683383054232 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 488192998527774672040908937365831200620332250961865475446769560093147096550498418432249220322241656721271215511752625653513189383923350735278007823055198534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G008082F01AtanPositive.hi) = N3.frac (1683383054232) 1099511627776 := root129_rup_cert (1683383054232 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082F01AtanValue.lo = N3.frac (841691527115) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G008082F01AtanValue.hi = N3.frac (210422881779) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1683383054230 : Int) * 549755813888 = (841691527115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082F01AtanPositive.lo) = q11EdgeS002G008082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1683383054232 : Int) * 137438953472 = (210422881779 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082F01AtanPositive.hi) = q11EdgeS002G008082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082F01 : EV := ⟨⟨((902067820021 : Rat) / 549755813888), ((1804135640047 : Rat) / 1099511627776)⟩, ⟨((747883322033 : Rat) / 549755813888), ((1495766644067 : Rat) / 1099511627776)⟩, ⟨((841691527115 : Rat) / 549755813888), ((210422881779 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G008082F01AtU_exact : edge q11EdgeS002G008082F01U q11EdgeS002G008082Y = q11EdgeS002G008082F01 := by
  refine q11Edge082_exact q11EdgeS002G008082F01U q11EdgeS002G008082Y q11EdgeS002G008082F01LogArgument q11EdgeS002G008082F01AtanArgument q11EdgeS002G008082F01LogValue q11EdgeS002G008082F01AtanValue q11EdgeS002G008082F01
    q11EdgeS002G008082F01LogArgument_exact q11EdgeS002G008082F01AtanArgument_exact q11EdgeS002G008082F01LogValue_exact q11EdgeS002G008082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082F01U = N3.frac (19563191859602531034101) (5023108504669233245000) := rfl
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
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (19563191859602531034101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19563191859602531034101 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082F01LogValue.lo = N3.frac (747883322033) (274877906944) := rfl
  have hBridge25 : q11EdgeS002G008082F01LogValue.hi = N3.frac (1495766644067) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (747883322033 : Int) * (549755813888 : Int) = (747883322033 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.lo) = N3.frac (747883322033) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1495766644067 : Int) * (1099511627776 : Int) = (1495766644067 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.hi) = N3.frac (1495766644067) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082F01AtanValue.lo = N3.frac (841691527115) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G008082F01AtanValue.hi = N3.frac (210422881779) (137438953472) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((747883322033 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (198127508145 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.lo) - (1 : Rat)) = N3.frac (198127508145) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (552296620846433794167576461312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19563191859602531034101 : Int) * (198127508145 : Int) * (552296620846433794167576461312000 : Int) = (775201290901119632784292230050529 : Int) * 5023108504669233245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS002G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.lo) - (1 : Rat))) = N3.frac (775201290901119632784292230050529) (552296620846433794167576461312000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (841691527115 : Int) * (4314817350362764016934191104 : Int) = (1023715756298763615090234375 : Int) * 1004621700933846649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082F01AtanValue.lo) = N3.frac (1023715756298763615090234375) (4314817350362764016934191104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (552296620846433794167576461312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (552296620846433794167576461312000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((775201290901119632784292230050529 : Int) * 4314817350362764016934191104 + (1023715756298763615090234375 : Int) * 552296620846433794167576461312000) * (552296620846433794167576461312000 : Int) = (906236907707361375515842230050529 : Int) * 552296620846433794167576461312000 * 4314817350362764016934191104 := rfl
  have hBridge57 : ((q11EdgeS002G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F01AtanValue.lo)) = N3.frac (906236907707361375515842230050529) (552296620846433794167576461312000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1495766644067 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (396255016291 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.hi) - (1 : Rat)) = N3.frac (396255016291) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19563191859602531034101 : Int) * (396255016291 : Int) * (5522966208464337941675764613120000 : Int) = (7752012909030759519702524831539391 : Int) * 5023108504669233245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.hi) - (1 : Rat))) = N3.frac (7752012909030759519702524831539391) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078704337590691004233547776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (210422881779 : Int) * (1078704337590691004233547776 : Int) = (255928939074994968778359375 : Int) * 1004621700933846649 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082F01AtanValue.hi) = N3.frac (255928939074994968778359375) (1078704337590691004233547776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078704337590691004233547776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7752012909030759519702524831539391 : Int) * 1078704337590691004233547776 + (255928939074994968778359375 : Int) * 5522966208464337941675764613120000) * (5522966208464337941675764613120000 : Int) = (9062369077094733759847724831539391 : Int) * 5522966208464337941675764613120000 * 1078704337590691004233547776 := rfl
  have hBridge77 : ((q11EdgeS002G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F01AtanValue.hi)) = N3.frac (9062369077094733759847724831539391) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (552296620846433794167576461312000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1804135640042 : Int) * 552296620846433794167576461312000 ≤ (906236907707361375515842230050529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 194953217595036405360432464789504 rfl
  have hInt80 : (906236907707361375515842230050529 : Int) * 1099511627776 < ((1804135640042 : Int)+1) * 552296620846433794167576461312000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 357343403251397388807143996522495 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F01AtanValue.lo))) = N3.frac (1804135640042) 1099511627776 := root129_rdn_cert (1804135640042 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5522966208464337941675764613120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1804135640047 : Int)-1) * 5522966208464337941675764613120000 < (9062369077094733759847724831539391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3079358076664791318322413270204415 rfl
  have hInt84 : (9062369077094733759847724831539391 : Int) * 1099511627776 ≤ (1804135640047 : Int) * 5522966208464337941675764613120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2443608131799546623353351342915584 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F01AtanValue.hi))) = N3.frac (1804135640047) 1099511627776 := root129_rup_cert (1804135640047 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082F01.g.lo = N3.frac (902067820021) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1804135640042 : Int) * 549755813888 = (902067820021 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F01AtanValue.lo))) = q11EdgeS002G008082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082F01.g.hi = N3.frac (1804135640047) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1804135640047 : Int) * 1099511627776 = (1804135640047 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082F01AtanValue.hi))) = q11EdgeS002G008082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082F01.l.lo = N3.frac (747883322033) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (747883322033 : Int) * 549755813888 = (747883322033 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.lo) = q11EdgeS002G008082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082F01.l.hi = N3.frac (1495766644067) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1495766644067 : Int) * 1099511627776 = (1495766644067 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082F01LogValue.hi) = q11EdgeS002G008082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082F01.a.lo = N3.frac (841691527115) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841691527115 : Int) * 549755813888 = (841691527115 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G008082F01AtanValue.lo = q11EdgeS002G008082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082F01.a.hi = N3.frac (210422881779) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (210422881779 : Int) * 137438953472 = (210422881779 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G008082F01AtanValue.hi = q11EdgeS002G008082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082F01_exact : edge (q11EdgeS002G008082X + frequencyEdge 1) q11EdgeS002G008082Y = q11EdgeS002G008082F01 := by
  rw [q11EdgeS002G008082F01U_exact]
  exact q11EdgeS002G008082F01AtU_exact

end Li2Lean.P0.Q11Data
end
