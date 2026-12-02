/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G012.Coordinates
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
def q11EdgeS004G012082F00U : Rat := ((14726833039907302131621 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082F00LogArgument : Rat := ((231484013108831408835668236010482010408087641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082F00AtanArgument : Rat := ((14726833039907302131621 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082F00U_exact : q11EdgeS004G012082X + frequencyEdge 0 = q11EdgeS004G012082F00U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 2 + (1 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (14726833039907302131621 : Int) * 5556984104937970645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G012082X + frequencyEdge 0) = N3.frac (14726833039907302131621) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082F00U = N3.frac (14726833039907302131621) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14726833039907302131621 : Int) * 5556984104937970645000 = (14726833039907302131621 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X + frequencyEdge 0) = q11EdgeS004G012082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082F00LogArgument_exact : q11EdgeS004G012082F00U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082F00LogArgument := by
  have hBridge1 : q11EdgeS004G012082F00U = N3.frac (14726833039907302131621) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14726833039907302131621 : Int) * (14726833039907302131621 : Int) * (30880072342533258745447043090881716025000000 : Int) = (216879611385305349538445736010482010408087641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082F00U * q11EdgeS004G012082F00U) = N3.frac (216879611385305349538445736010482010408087641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00U ^ 2) = (q11EdgeS004G012082F00U * q11EdgeS004G012082F00U) := pow_two q11EdgeS004G012082F00U
  have hBridge8 : (q11EdgeS004G012082F00U ^ 2) = N3.frac (216879611385305349538445736010482010408087641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt10 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (764314116670000000 : Int) * (764314116670000000 : Int) * (1235202893701330349817881723635268641 : Int) = (584176068941042371888900000000000000 : Int) * 1111396820987594129 * 1111396820987594129 := rfl
  have hBridge14 : (q11EdgeS004G012082Y * q11EdgeS004G012082Y) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G012082Y ^ 2) = (q11EdgeS004G012082Y * q11EdgeS004G012082Y) := pow_two q11EdgeS004G012082Y
  have hBridge16 : (q11EdgeS004G012082Y ^ 2) = N3.frac (584176068941042371888900000000000000) (1235202893701330349817881723635268641) := hBridge15.trans hBridge14
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1235202893701330349817881723635268641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((216879611385305349538445736010482010408087641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (231484013108831408835668236010482010408087641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082F00U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (231484013108831408835668236010482010408087641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082F00LogArgument = N3.frac (231484013108831408835668236010482010408087641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (231484013108831408835668236010482010408087641 : Int) * 30880072342533258745447043090881716025000000 = (231484013108831408835668236010482010408087641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082F00U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082F00AtanArgument_exact : q11EdgeS004G012082F00U / q11EdgeS004G012082Y = q11EdgeS004G012082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G012082F00U = N3.frac (14726833039907302131621) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14726833039907302131621 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (14726833039907302131621 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082F00U / q11EdgeS004G012082Y) = N3.frac (14726833039907302131621) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082F00AtanArgument = N3.frac (14726833039907302131621) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14726833039907302131621 : Int) * 3821570583350000000000 = (14726833039907302131621 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082F00U / q11EdgeS004G012082Y) = q11EdgeS004G012082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082F00LogK : Int := 3
def q11EdgeS004G012082F00LogDown : Rat := ((1030273509539 : Rat) / 1099511627776)
def q11EdgeS004G012082F00LogUp : Rat := ((257568377385 : Rat) / 274877906944)
def q11EdgeS004G012082F00LogY : Rat := ((-69238118237 : Rat) / 2129785137315)
theorem q11EdgeS004G012082F00LogK_exact : logRed q11EdgeS004G012082F00LogArgument = q11EdgeS004G012082F00LogK := by
  have hBridge1 : q11EdgeS004G012082F00LogArgument = N3.frac (231484013108831408835668236010482010408087641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-7251628110886996775099327673487383587302039 : Int) * 231484013108831408835668236010482010408087641 + (54359845989377249995926460766448964817551226 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082F00LogArgument.num = (231484013108831408835668236010482010408087641 : Int) ∧ q11EdgeS004G012082F00LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (-7251628110886996775099327673487383587302039) (54359845989377249995926460766448964817551226) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 231484013108831408835668236010482010408087641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (231484013108831408835668236010482010408087641 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 231484013108831408835668236010482010408087641 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (247040578740266069963576344727053728200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (231484013108831408835668236010482010408087641 : Int) * 1 * (247040578740266069963576344727053728200000000 : Int) = (231484013108831408835668236010482010408087641 : Int) * 30880072342533258745447043090881716025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082F00LogArgument / pow2z (3 : Int)) = N3.frac (231484013108831408835668236010482010408087641) (247040578740266069963576344727053728200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (247040578740266069963576344727053728200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247040578740266069963576344727053728199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (231484013108831408835668236010482010408087641 : Int) * 3 ≤ (4 : Int) * 247040578740266069963576344727053728200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293710275634570053347300670876768881575737077 rfl
  have hBridge42 : (q11EdgeS004G012082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (247040578740266069963576344727053728200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247040578740266069963576344727053728199999999 rfl
  have hInt45 : (2 : Int) * 247040578740266069963576344727053728200000000 ≤ (231484013108831408835668236010482010408087641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200370881845962086579852018577338574824262923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G012082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 231484013108831408835668236010482010408087641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G012082F00LogDown_exact : rdn (q11EdgeS004G012082F00LogArgument / pow2z q11EdgeS004G012082F00LogK) = q11EdgeS004G012082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogArgument = N3.frac (231484013108831408835668236010482010408087641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247040578740266069963576344727053728200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231484013108831408835668236010482010408087641 : Int) * 1 * (247040578740266069963576344727053728200000000 : Int) = (231484013108831408835668236010482010408087641 : Int) * 30880072342533258745447043090881716025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F00LogArgument / pow2z q11EdgeS004G012082F00LogK) = N3.frac (231484013108831408835668236010482010408087641) (247040578740266069963576344727053728200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (247040578740266069963576344727053728200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1030273509539 : Int) * 247040578740266069963576344727053728200000000 ≤ (231484013108831408835668236010482010408087641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132549134044216482880673870133202891377916416 rfl
  have hInt18 : (231484013108831408835668236010482010408087641 : Int) * 1099511627776 < ((1030273509539 : Int)+1) * 247040578740266069963576344727053728200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114491444696049587082902474593850836822083583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082F00LogArgument / pow2z q11EdgeS004G012082F00LogK)) = N3.frac (1030273509539) 1099511627776 := root129_rdn_cert (1030273509539 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F00LogDown = N3.frac (1030273509539) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1030273509539 : Int) * 1099511627776 = (1030273509539 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082F00LogArgument / pow2z q11EdgeS004G012082F00LogK)) = q11EdgeS004G012082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F00LogUp_exact : rup (q11EdgeS004G012082F00LogArgument / pow2z q11EdgeS004G012082F00LogK) = q11EdgeS004G012082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G012082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogArgument = N3.frac (231484013108831408835668236010482010408087641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247040578740266069963576344727053728200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (231484013108831408835668236010482010408087641 : Int) * 1 * (247040578740266069963576344727053728200000000 : Int) = (231484013108831408835668236010482010408087641 : Int) * 30880072342533258745447043090881716025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F00LogArgument / pow2z q11EdgeS004G012082F00LogK) = N3.frac (231484013108831408835668236010482010408087641) (247040578740266069963576344727053728200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (247040578740266069963576344727053728200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1030273509540 : Int)-1) * 247040578740266069963576344727053728200000000 < (231484013108831408835668236010482010408087641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132549134044216482880673870133202891377916415 rfl
  have hInt18 : (231484013108831408835668236010482010408087641 : Int) * 1099511627776 ≤ (1030273509540 : Int) * 247040578740266069963576344727053728200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 114491444696049587082902474593850836822083584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082F00LogArgument / pow2z q11EdgeS004G012082F00LogK)) = N3.frac (1030273509540) 1099511627776 := root129_rup_cert (1030273509540 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F00LogUp = N3.frac (257568377385) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1030273509540 : Int) * 274877906944 = (257568377385 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082F00LogArgument / pow2z q11EdgeS004G012082F00LogK)) = q11EdgeS004G012082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F00LogY_exact : logCoordinate q11EdgeS004G012082F00LogDown = q11EdgeS004G012082F00LogY := by
  have hBridge1 : q11EdgeS004G012082F00LogDown = N3.frac (1030273509539) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1030273509539 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-69238118237 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082F00LogDown - (1 : Rat)) = N3.frac (-69238118237) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1030273509539 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2129785137315 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082F00LogDown + (1 : Rat)) = N3.frac (2129785137315) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-69238118237 : Int) * 1099511627776 * (2129785137315 : Int) = (-69238118237 : Int) * 1099511627776 * (2129785137315 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082F00LogDown - (1 : Rat)) / (q11EdgeS004G012082F00LogDown + (1 : Rat))) = N3.frac (-69238118237) (2129785137315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082F00LogDown = ((q11EdgeS004G012082F00LogDown - (1 : Rat)) / (q11EdgeS004G012082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082F00LogDown = N3.frac (-69238118237) (2129785137315) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt23 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-69238118237 : Int) * 2129785137315 = (-69238118237 : Int) * 2129785137315 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082F00LogDown = q11EdgeS004G012082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082F00LogH0 : Rat := ((147911421839027937991054312603396074770778044955310009554210410939346229598885521269171076250636431896036206436434016231567868 : Rat) / 147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125)
def q11EdgeS004G012082F00LogH1 : Rat := ((10872547684070212582142547398441943342170740039807913589455226224057034169747340191294991663505123247 : Rat) / 32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125)
def q11EdgeS004G012082F00LogH2 : Rat := ((1438346326900054307217919948744052102394720236534464141737728048541931845088 : Rat) / 7186302213435096447865718192004999576562049478582403589927146708093726453125)
def q11EdgeS004G012082F00LogH3 : Rat := ((226512934868108554331233500678209393308450591953127 : Rat) / 1584287126038940861221590554409138455038708062748125)
def q11EdgeS004G012082F00LogH4 : Rat := ((5548775255062179398599444 : Rat) / 49895832042406607459501475)
def q11EdgeS004G012082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F00LogP1 : Rat := ((4793917017000791988169 : Rat) / 4535984731127873405409225)
def q11EdgeS004G012082F00LogP2 : Rat := ((22981640365889771740121264170991259835972561 : Rat) / 20575157481025205989890786420897902013489715100625)
def q11EdgeS004G012082F00LogP3 : Rat := ((110172076828631284278487027483243684869786237593763032148920630809 : Rat) / 93328600174481772050204132363701293202104538682888358310742165040178265625)
def q11EdgeS004G012082F00LogP4 : Rat := ((528155793907094161502605963083280420682040380397306567889961973567291088538720744898721 : Rat) / 423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625)
def q11EdgeS004G012082F00LogP5 : Rat := ((2531935048038781910988852237131690836075982934722690695665609414888375789115152227648396341763611654135231849 : Rat) / 1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625)
def q11EdgeS004G012082F00LogP6 : Rat := ((12137886512733834341643961198810806351110309577405844998848279386035611393166698242749710355084057224732906041186260056550479994481 : Rat) / 8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625)
theorem q11EdgeS004G012082F00LogH6_exact : hsum (q11EdgeS004G012082F00LogY ^ 2) 6 0 = q11EdgeS004G012082F00LogH6 := by
  have hBridge1 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt2 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge6 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge8 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082F00LogH5_exact : hsum (q11EdgeS004G012082F00LogY ^ 2) 5 1 = q11EdgeS004G012082F00LogH5 := by
  have hBridge1 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt2 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge6 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge8 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4793917017000791988169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4535984731127873405409225 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH6)) = q11EdgeS004G012082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 5 0 q11EdgeS004G012082F00LogH6 q11EdgeS004G012082F00LogH5 q11EdgeS004G012082F00LogH6_exact hBridge32
theorem q11EdgeS004G012082F00LogH4_exact : hsum (q11EdgeS004G012082F00LogY ^ 2) 4 2 = q11EdgeS004G012082F00LogH4 := by
  have hBridge1 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt2 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge6 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge8 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogH4 = N3.frac (5548775255062179398599444) (49895832042406607459501475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49895832042406607459501475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4793917017000791988169 : Int) * (1 : Int) * (49895832042406607459501475 : Int) = (4793917017000791988169 : Int) * 4535984731127873405409225 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH5) = N3.frac (4793917017000791988169) (49895832042406607459501475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49895832042406607459501475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49895832042406607459501475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49895832042406607459501475 + (4793917017000791988169 : Int) * 9) * (49895832042406607459501475 : Int) = (5548775255062179398599444 : Int) * 9 * 49895832042406607459501475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH5)) = N3.frac (5548775255062179398599444) (49895832042406607459501475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49895832042406607459501475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49895832042406607459501475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5548775255062179398599444 : Int) * 49895832042406607459501475 = (5548775255062179398599444 : Int) * 49895832042406607459501475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH5)) = q11EdgeS004G012082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 4 1 q11EdgeS004G012082F00LogH5 q11EdgeS004G012082F00LogH4 q11EdgeS004G012082F00LogH5_exact hBridge32
theorem q11EdgeS004G012082F00LogH3_exact : hsum (q11EdgeS004G012082F00LogY ^ 2) 3 3 = q11EdgeS004G012082F00LogH3 := by
  have hBridge1 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt2 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge6 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge8 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogH3 = N3.frac (226512934868108554331233500678209393308450591953127) (1584287126038940861221590554409138455038708062748125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F00LogH4 = N3.frac (5548775255062179398599444) (49895832042406607459501475) := rfl
  have hInt19 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49895832042406607459501475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226326732291277265888798650629876922148386866106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4793917017000791988169 : Int) * (5548775255062179398599444 : Int) * (226326732291277265888798650629876922148386866106875 : Int) = (26600368118755491776407149761781594294817978036 : Int) * 4535984731127873405409225 * 49895832042406607459501475 := rfl
  have hBridge23 : ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH4) = N3.frac (26600368118755491776407149761781594294817978036) (226326732291277265888798650629876922148386866106875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226326732291277265888798650629876922148386866106875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1584287126038940861221590554409138455038708062748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226326732291277265888798650629876922148386866106875 + (26600368118755491776407149761781594294817978036 : Int) * 7) * (1584287126038940861221590554409138455038708062748125 : Int) = (226512934868108554331233500678209393308450591953127 : Int) * 7 * 226326732291277265888798650629876922148386866106875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH4)) = N3.frac (226512934868108554331233500678209393308450591953127) (1584287126038940861221590554409138455038708062748125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1584287126038940861221590554409138455038708062748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1584287126038940861221590554409138455038708062748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226512934868108554331233500678209393308450591953127 : Int) * 1584287126038940861221590554409138455038708062748125 = (226512934868108554331233500678209393308450591953127 : Int) * 1584287126038940861221590554409138455038708062748125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH4)) = q11EdgeS004G012082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 3 2 q11EdgeS004G012082F00LogH4 q11EdgeS004G012082F00LogH3 q11EdgeS004G012082F00LogH4_exact hBridge32
theorem q11EdgeS004G012082F00LogH2_exact : hsum (q11EdgeS004G012082F00LogY ^ 2) 2 4 = q11EdgeS004G012082F00LogH2 := by
  have hBridge1 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt2 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge6 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge8 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogH2 = N3.frac (1438346326900054307217919948744052102394720236534464141737728048541931845088) (7186302213435096447865718192004999576562049478582403589927146708093726453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F00LogH3 = N3.frac (226512934868108554331233500678209393308450591953127) (1584287126038940861221590554409138455038708062748125) := rfl
  have hInt19 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1584287126038940861221590554409138455038708062748125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7186302213435096447865718192004999576562049478582403589927146708093726453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4793917017000791988169 : Int) * (226512934868108554331233500678209393308450591953127 : Int) * (7186302213435096447865718192004999576562049478582403589927146708093726453125 : Int) = (1085884213035017644776310343052187082310340817983423752298706923186554463 : Int) * 4535984731127873405409225 * 1584287126038940861221590554409138455038708062748125 := rfl
  have hBridge23 : ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH3) = N3.frac (1085884213035017644776310343052187082310340817983423752298706923186554463) (7186302213435096447865718192004999576562049478582403589927146708093726453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7186302213435096447865718192004999576562049478582403589927146708093726453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7186302213435096447865718192004999576562049478582403589927146708093726453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7186302213435096447865718192004999576562049478582403589927146708093726453125 + (1085884213035017644776310343052187082310340817983423752298706923186554463 : Int) * 5) * (7186302213435096447865718192004999576562049478582403589927146708093726453125 : Int) = (1438346326900054307217919948744052102394720236534464141737728048541931845088 : Int) * 5 * 7186302213435096447865718192004999576562049478582403589927146708093726453125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH3)) = N3.frac (1438346326900054307217919948744052102394720236534464141737728048541931845088) (7186302213435096447865718192004999576562049478582403589927146708093726453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7186302213435096447865718192004999576562049478582403589927146708093726453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7186302213435096447865718192004999576562049478582403589927146708093726453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1438346326900054307217919948744052102394720236534464141737728048541931845088 : Int) * 7186302213435096447865718192004999576562049478582403589927146708093726453125 = (1438346326900054307217919948744052102394720236534464141737728048541931845088 : Int) * 7186302213435096447865718192004999576562049478582403589927146708093726453125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH3)) = q11EdgeS004G012082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 2 3 q11EdgeS004G012082F00LogH3 q11EdgeS004G012082F00LogH2 q11EdgeS004G012082F00LogH3_exact hBridge32
theorem q11EdgeS004G012082F00LogH1_exact : hsum (q11EdgeS004G012082F00LogY ^ 2) 1 5 = q11EdgeS004G012082F00LogH1 := by
  have hBridge1 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt2 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge6 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge8 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogH1 = N3.frac (10872547684070212582142547398441943342170740039807913589455226224057034169747340191294991663505123247) (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F00LogH2 = N3.frac (1438346326900054307217919948744052102394720236534464141737728048541931845088) (7186302213435096447865718192004999576562049478582403589927146708093726453125) := rfl
  have hInt19 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7186302213435096447865718192004999576562049478582403589927146708093726453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4793917017000791988169 : Int) * (1438346326900054307217919948744052102394720236534464141737728048541931845088 : Int) * (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 : Int) = (6895312932866754354869961819084653235108870168551048951048194619984380129936955730217714036763872 : Int) * 4535984731127873405409225 * 7186302213435096447865718192004999576562049478582403589927146708093726453125 := rfl
  have hBridge23 : ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH2) = N3.frac (6895312932866754354869961819084653235108870168551048951048194619984380129936955730217714036763872) (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 + (6895312932866754354869961819084653235108870168551048951048194619984380129936955730217714036763872 : Int) * 3) * (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 : Int) = (10872547684070212582142547398441943342170740039807913589455226224057034169747340191294991663505123247 : Int) * 3 * 32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH2)) = N3.frac (10872547684070212582142547398441943342170740039807913589455226224057034169747340191294991663505123247) (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10872547684070212582142547398441943342170740039807913589455226224057034169747340191294991663505123247 : Int) * 32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 = (10872547684070212582142547398441943342170740039807913589455226224057034169747340191294991663505123247 : Int) * 32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH2)) = q11EdgeS004G012082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 1 4 q11EdgeS004G012082F00LogH2 q11EdgeS004G012082F00LogH1 q11EdgeS004G012082F00LogH2_exact hBridge32
theorem q11EdgeS004G012082F00LogH0_exact : hsum (q11EdgeS004G012082F00LogY ^ 2) 0 6 = q11EdgeS004G012082F00LogH0 := by
  have hBridge1 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt2 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge6 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge8 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F00LogH0 = N3.frac (147911421839027937991054312603396074770778044955310009554210410939346229598885521269171076250636431896036206436434016231567868) (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F00LogH1 = N3.frac (10872547684070212582142547398441943342170740039807913589455226224057034169747340191294991663505123247) (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125) := rfl
  have hInt19 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4793917017000791988169 : Int) * (10872547684070212582142547398441943342170740039807913589455226224057034169747340191294991663505123247 : Int) * (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 : Int) = (52122091360816742849473340251250283312793252144478781912644463211687093747226912447780764433701072030662043885682510864743 : Int) * 4535984731127873405409225 * 32596957113412037483363032309868576066806893508918087621512534088311149368852209706694321848405078125 := rfl
  have hBridge23 : ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH1) = N3.frac (52122091360816742849473340251250283312793252144478781912644463211687093747226912447780764433701072030662043885682510864743) (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 + (52122091360816742849473340251250283312793252144478781912644463211687093747226912447780764433701072030662043885682510864743 : Int) * 1) * (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 : Int) = (147911421839027937991054312603396074770778044955310009554210410939346229598885521269171076250636431896036206436434016231567868 : Int) * 1 * 147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH1)) = N3.frac (147911421839027937991054312603396074770778044955310009554210410939346229598885521269171076250636431896036206436434016231567868) (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147911421839027937991054312603396074770778044955310009554210410939346229598885521269171076250636431896036206436434016231567868 : Int) * 147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 = (147911421839027937991054312603396074770778044955310009554210410939346229598885521269171076250636431896036206436434016231567868 : Int) * 147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F00LogY ^ 2) * q11EdgeS004G012082F00LogH1)) = q11EdgeS004G012082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 0 5 q11EdgeS004G012082F00LogH1 q11EdgeS004G012082F00LogH0 q11EdgeS004G012082F00LogH1_exact hBridge32
theorem q11EdgeS004G012082F00LogP0_exact : (q11EdgeS004G012082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F00LogP0 := by
  have hBridge1 : q11EdgeS004G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082F00LogP1_exact : (q11EdgeS004G012082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F00LogP1 := by
  have hBridge1 : q11EdgeS004G012082F00LogP1 = N3.frac (4793917017000791988169) (4535984731127873405409225) := rfl
  have hBridge2 : q11EdgeS004G012082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt4 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge8 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge10 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4793917017000791988169 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 1 * 4535984731127873405409225 := rfl
  have hBridge15 : (q11EdgeS004G012082F00LogP0 * (q11EdgeS004G012082F00LogY ^ 2)) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4793917017000791988169 : Int) * 4535984731127873405409225 = (4793917017000791988169 : Int) * 4535984731127873405409225 := rfl
  have hBridge19 : (q11EdgeS004G012082F00LogP0 * (q11EdgeS004G012082F00LogY ^ 2)) = q11EdgeS004G012082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 0 q11EdgeS004G012082F00LogP0 q11EdgeS004G012082F00LogP1 q11EdgeS004G012082F00LogP0_exact hBridge19
theorem q11EdgeS004G012082F00LogP2_exact : (q11EdgeS004G012082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F00LogP2 := by
  have hBridge1 : q11EdgeS004G012082F00LogP2 = N3.frac (22981640365889771740121264170991259835972561) (20575157481025205989890786420897902013489715100625) := rfl
  have hBridge2 : q11EdgeS004G012082F00LogP1 = N3.frac (4793917017000791988169) (4535984731127873405409225) := rfl
  have hBridge3 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt4 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge8 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge10 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge9.trans hBridge8
  have hInt11 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20575157481025205989890786420897902013489715100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4793917017000791988169 : Int) * (4793917017000791988169 : Int) * (20575157481025205989890786420897902013489715100625 : Int) = (22981640365889771740121264170991259835972561 : Int) * 4535984731127873405409225 * 4535984731127873405409225 := rfl
  have hBridge15 : (q11EdgeS004G012082F00LogP1 * (q11EdgeS004G012082F00LogY ^ 2)) = N3.frac (22981640365889771740121264170991259835972561) (20575157481025205989890786420897902013489715100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20575157481025205989890786420897902013489715100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20575157481025205989890786420897902013489715100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22981640365889771740121264170991259835972561 : Int) * 20575157481025205989890786420897902013489715100625 = (22981640365889771740121264170991259835972561 : Int) * 20575157481025205989890786420897902013489715100625 := rfl
  have hBridge19 : (q11EdgeS004G012082F00LogP1 * (q11EdgeS004G012082F00LogY ^ 2)) = q11EdgeS004G012082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 1 q11EdgeS004G012082F00LogP1 q11EdgeS004G012082F00LogP2 q11EdgeS004G012082F00LogP1_exact hBridge19
theorem q11EdgeS004G012082F00LogP3_exact : (q11EdgeS004G012082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F00LogP3 := by
  have hBridge1 : q11EdgeS004G012082F00LogP3 = N3.frac (110172076828631284278487027483243684869786237593763032148920630809) (93328600174481772050204132363701293202104538682888358310742165040178265625) := rfl
  have hBridge2 : q11EdgeS004G012082F00LogP2 = N3.frac (22981640365889771740121264170991259835972561) (20575157481025205989890786420897902013489715100625) := rfl
  have hBridge3 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt4 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge8 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge10 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge9.trans hBridge8
  have hInt11 : (20575157481025205989890786420897902013489715100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93328600174481772050204132363701293202104538682888358310742165040178265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22981640365889771740121264170991259835972561 : Int) * (4793917017000791988169 : Int) * (93328600174481772050204132363701293202104538682888358310742165040178265625 : Int) = (110172076828631284278487027483243684869786237593763032148920630809 : Int) * 20575157481025205989890786420897902013489715100625 * 4535984731127873405409225 := rfl
  have hBridge15 : (q11EdgeS004G012082F00LogP2 * (q11EdgeS004G012082F00LogY ^ 2)) = N3.frac (110172076828631284278487027483243684869786237593763032148920630809) (93328600174481772050204132363701293202104538682888358310742165040178265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93328600174481772050204132363701293202104538682888358310742165040178265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93328600174481772050204132363701293202104538682888358310742165040178265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (110172076828631284278487027483243684869786237593763032148920630809 : Int) * 93328600174481772050204132363701293202104538682888358310742165040178265625 = (110172076828631284278487027483243684869786237593763032148920630809 : Int) * 93328600174481772050204132363701293202104538682888358310742165040178265625 := rfl
  have hBridge19 : (q11EdgeS004G012082F00LogP2 * (q11EdgeS004G012082F00LogY ^ 2)) = q11EdgeS004G012082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 2 q11EdgeS004G012082F00LogP2 q11EdgeS004G012082F00LogP3 q11EdgeS004G012082F00LogP2_exact hBridge19
theorem q11EdgeS004G012082F00LogP4_exact : (q11EdgeS004G012082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F00LogP4 := by
  have hBridge1 : q11EdgeS004G012082F00LogP4 = N3.frac (528155793907094161502605963083280420682040380397306567889961973567291088538720744898721) (423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625) := rfl
  have hBridge2 : q11EdgeS004G012082F00LogP3 = N3.frac (110172076828631284278487027483243684869786237593763032148920630809) (93328600174481772050204132363701293202104538682888358310742165040178265625) := rfl
  have hBridge3 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt4 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge8 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge10 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge9.trans hBridge8
  have hInt11 : (93328600174481772050204132363701293202104538682888358310742165040178265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110172076828631284278487027483243684869786237593763032148920630809 : Int) * (4793917017000791988169 : Int) * (423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625 : Int) = (528155793907094161502605963083280420682040380397306567889961973567291088538720744898721 : Int) * 93328600174481772050204132363701293202104538682888358310742165040178265625 * 4535984731127873405409225 := rfl
  have hBridge15 : (q11EdgeS004G012082F00LogP3 * (q11EdgeS004G012082F00LogY ^ 2)) = N3.frac (528155793907094161502605963083280420682040380397306567889961973567291088538720744898721) (423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (528155793907094161502605963083280420682040380397306567889961973567291088538720744898721 : Int) * 423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625 = (528155793907094161502605963083280420682040380397306567889961973567291088538720744898721 : Int) * 423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625 := rfl
  have hBridge19 : (q11EdgeS004G012082F00LogP3 * (q11EdgeS004G012082F00LogY ^ 2)) = q11EdgeS004G012082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 3 q11EdgeS004G012082F00LogP3 q11EdgeS004G012082F00LogP4 q11EdgeS004G012082F00LogP3_exact hBridge19
theorem q11EdgeS004G012082F00LogP5_exact : (q11EdgeS004G012082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F00LogP5 := by
  have hBridge1 : q11EdgeS004G012082F00LogP5 = N3.frac (2531935048038781910988852237131690836075982934722690695665609414888375789115152227648396341763611654135231849) (1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625) := rfl
  have hBridge2 : q11EdgeS004G012082F00LogP4 = N3.frac (528155793907094161502605963083280420682040380397306567889961973567291088538720744898721) (423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625) := rfl
  have hBridge3 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt4 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge8 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge10 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge9.trans hBridge8
  have hInt11 : (423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (528155793907094161502605963083280420682040380397306567889961973567291088538720744898721 : Int) * (4793917017000791988169 : Int) * (1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625 : Int) = (2531935048038781910988852237131690836075982934722690695665609414888375789115152227648396341763611654135231849 : Int) * 423337105368987499783935484543747741127362253362572566513149793354690251543535190996030153875390625 * 4535984731127873405409225 := rfl
  have hBridge15 : (q11EdgeS004G012082F00LogP4 * (q11EdgeS004G012082F00LogY ^ 2)) = N3.frac (2531935048038781910988852237131690836075982934722690695665609414888375789115152227648396341763611654135231849) (1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2531935048038781910988852237131690836075982934722690695665609414888375789115152227648396341763611654135231849 : Int) * 1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625 = (2531935048038781910988852237131690836075982934722690695665609414888375789115152227648396341763611654135231849 : Int) * 1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625 := rfl
  have hBridge19 : (q11EdgeS004G012082F00LogP4 * (q11EdgeS004G012082F00LogY ^ 2)) = q11EdgeS004G012082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 4 q11EdgeS004G012082F00LogP4 q11EdgeS004G012082F00LogP5 q11EdgeS004G012082F00LogP4_exact hBridge19
theorem q11EdgeS004G012082F00LogP6_exact : (q11EdgeS004G012082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F00LogP6 := by
  have hBridge1 : q11EdgeS004G012082F00LogP6 = N3.frac (12137886512733834341643961198810806351110309577405844998848279386035611393166698242749710355084057224732906041186260056550479994481) (8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625) := rfl
  have hBridge2 : q11EdgeS004G012082F00LogP5 = N3.frac (2531935048038781910988852237131690836075982934722690695665609414888375789115152227648396341763611654135231849) (1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625) := rfl
  have hBridge3 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hInt4 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge8 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge10 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge9.trans hBridge8
  have hInt11 : (1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2531935048038781910988852237131690836075982934722690695665609414888375789115152227648396341763611654135231849 : Int) * (4793917017000791988169 : Int) * (8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625 : Int) = (12137886512733834341643961198810806351110309577405844998848279386035611393166698242749710355084057224732906041186260056550479994481 : Int) * 1920250646073598977249413496923958759577470801339812087951919045144604448118679147489912928392243257454617459643484853515625 * 4535984731127873405409225 := rfl
  have hBridge15 : (q11EdgeS004G012082F00LogP5 * (q11EdgeS004G012082F00LogY ^ 2)) = N3.frac (12137886512733834341643961198810806351110309577405844998848279386035611393166698242749710355084057224732906041186260056550479994481) (8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12137886512733834341643961198810806351110309577405844998848279386035611393166698242749710355084057224732906041186260056550479994481 : Int) * 8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625 = (12137886512733834341643961198810806351110309577405844998848279386035611393166698242749710355084057224732906041186260056550479994481 : Int) * 8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625 := rfl
  have hBridge19 : (q11EdgeS004G012082F00LogP5 * (q11EdgeS004G012082F00LogY ^ 2)) = q11EdgeS004G012082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00LogY ^ 2) 5 q11EdgeS004G012082F00LogP5 q11EdgeS004G012082F00LogP6 q11EdgeS004G012082F00LogP5_exact hBridge19
def q11EdgeS004G012082F00LogPositive : QI := ⟨((34607124111 : Rat) / 17179869184), ((1107427971553 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082F00LogPositive_exact : logPos q11EdgeS004G012082F00LogArgument q11EdgeS004G012082F00LogK = q11EdgeS004G012082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082F00LogArgument q11EdgeS004G012082F00LogK q11EdgeS004G012082F00LogDown q11EdgeS004G012082F00LogUp q11EdgeS004G012082F00LogY q11EdgeS004G012082F00LogH0 q11EdgeS004G012082F00LogP6 q11EdgeS004G012082F00LogPositive
    q11EdgeS004G012082F00LogDown_exact q11EdgeS004G012082F00LogUp_exact q11EdgeS004G012082F00LogY_exact q11EdgeS004G012082F00LogH0_exact q11EdgeS004G012082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F00LogDown = N3.frac (1030273509539) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082F00LogUp = N3.frac (257568377385) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G012082F00LogY = N3.frac (-69238118237) (2129785137315) := rfl
  have hBridge7 : q11EdgeS004G012082F00LogH0 = N3.frac (147911421839027937991054312603396074770778044955310009554210410939346229598885521269171076250636431896036206436434016231567868) (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125) := rfl
  have hBridge8 : q11EdgeS004G012082F00LogP6 = N3.frac (12137886512733834341643961198810806351110309577405844998848279386035611393166698242749710355084057224732906041186260056550479994481) (8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1030273509539 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1030273509538 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2129785137315 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2129785137314 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-69238118237 : Int) * 1 < (0 : Int) * 2129785137315 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69238118236 rfl
  have hBridge16 : q11EdgeS004G012082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082F00LogY) = N3.frac (69238118237) (2129785137315) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-69238118237) (2129785137315))
  have hInt18 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-69238118237 : Int) * (147911421839027937991054312603396074770778044955310009554210410939346229598885521269171076250636431896036206436434016231567868 : Int) * (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 : Int) = (-10241108513893400351770922744322696712720822949099455822504020093794812480447784805062245280422107918117552952878758840490073216474008716 : Int) * 2129785137315 * 147859299747667121248204839263144824487465251703165530772297766476134542505138294356723295486202730824005544392548333720703125 := rfl
  have hBridge22 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0) = N3.frac (-10241108513893400351770922744322696712720822949099455822504020093794812480447784805062245280422107918117552952878758840490073216474008716) (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10241108513893400351770922744322696712720822949099455822504020093794812480447784805062245280422107918117552952878758840490073216474008716 : Int) * (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 : Int) = (-20482217027786800703541845488645393425441645898198911645008040187589624960895569610124490560844215836235105905757517680980146432948017432 : Int) * 1 * 314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) = N3.frac (-20482217027786800703541845488645393425441645898198911645008040187589624960895569610124490560844215836235105905757517680980146432948017432) (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18550913307533875141249403635901861208631763785792620491758326871149754457251871202038134341279557203849847822846228812584200795845619450778832232851688232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69238118237 : Int) * (12137886512733834341643961198810806351110309577405844998848279386035611393166698242749710355084057224732906041186260056550479994481 : Int) * (18550913307533875141249403635901861208631763785792620491758326871149754457251871202038134341279557203849847822846228812584200795845619450778832232851688232421875 : Int) = (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997 : Int) * 2129785137315 * 8710227610528279052373251553217260981086622437421176549402624673348881429980123648310724121680110638090443661429185313745574994129449278633056640625 := rfl
  have hBridge32 : ((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) = N3.frac (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997) (18550913307533875141249403635901861208631763785792620491758326871149754457251871202038134341279557203849847822846228812584200795845619450778832232851688232421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2129785137315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-69238118237 : Int) * (-69238118237 : Int) * (4535984731127873405409225 : Int) = (4793917017000791988169 : Int) * 2129785137315 * 2129785137315 := rfl
  have hBridge37 : (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) = N3.frac (4793917017000791988169) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082F00LogY ^ 2) = (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogY) := pow_two q11EdgeS004G012082F00LogY
  have hBridge39 : (q11EdgeS004G012082F00LogY ^ 2) = N3.frac (4793917017000791988169) (4535984731127873405409225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4535984731127873405409225 - (4793917017000791988169 : Int) * 1) * (4535984731127873405409225 : Int) = (4531190814110872613421056 : Int) * 1 * 4535984731127873405409225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2)) = N3.frac (4531190814110872613421056) (4535984731127873405409225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18550913307533875141249403635901861208631763785792620491758326871149754457251871202038134341279557203849847822846228812584200795845619450778832232851688232421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4535984731127873405409225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18531307523066478962965864508999725965827789385667421822126217587542422178337791156659750419617248061298489450814376639179673100380355992620615755366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4531190814110872613421056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997 : Int) * 4535984731127873405409225 * (18531307523066478962965864508999725965827789385667421822126217587542422178337791156659750419617248061298489450814376639179673100380355992620615755366400000000000 : Int) = (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997 : Int) * 18550913307533875141249403635901861208631763785792620491758326871149754457251871202038134341279557203849847822846228812584200795845619450778832232851688232421875 * (4531190814110872613421056 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))) = N3.frac (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997) (18531307523066478962965864508999725965827789385667421822126217587542422178337791156659750419617248061298489450814376639179673100380355992620615755366400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18531307523066478962965864508999725965827789385667421822126217587542422178337791156659750419617248061298489450814376639179673100380355992620615755366400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997 : Int) * (9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000 : Int) = (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997 : Int) * 1 * 18531307523066478962965864508999725965827789385667421822126217587542422178337791156659750419617248061298489450814376639179673100380355992620615755366400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2)))) = N3.frac (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997) (9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G012082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G012082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G012082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((257568377385 : Int) * 1099511627776 - (1030273509539 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G012082F00LogUp - q11EdgeS004G012082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1030273509539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1030273509539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1030273509539 : Int) = (1 : Int) * 1099511627776 * (1030273509539 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082F00LogUp - q11EdgeS004G012082F00LogDown) / q11EdgeS004G012082F00LogDown) = N3.frac (1) (1030273509539) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (142691067927611888014837156719297889936873978269639148030371875424076650773200991906280078231052810071998368771270700121683482872928741143178741316321280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20482217027786800703541845488645393425441645898198911645008040187589624960895569610124490560844215836235105905757517680980146432948017432 : Int) * 9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000 - (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997 : Int) * 314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375) * (142691067927611888014837156719297889936873978269639148030371875424076650773200991906280078231052810071998368771270700121683482872928741143178741316321280000000000 : Int) = (-9280883364893285115828780502997780546557188000032514091000373085281446375155614522199279273928941996820735574644503630750327701582447342064857796374145240314773 : Int) * 314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 * 9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) = N3.frac (-9280883364893285115828780502997780546557188000032514091000373085281446375155614522199279273928941996820735574644503630750327701582447342064857796374145240314773) (142691067927611888014837156719297889936873978269639148030371875424076650773200991906280078231052810071998368771270700121683482872928741143178741316321280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (142691067927611888014837156719297889936873978269639148030371875424076650773200991906280078231052810071998368771270700121683482872928741143178741316321280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6967337301152924219474470542934467282073924720197224024920501729691242713535204682923831944875625491796795350159702154379076312154723688631774478336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9280883364893285115828780502997780546557188000032514091000373085281446375155614522199279273928941996820735574644503630750327701582447342064857796374145240314773 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 142691067927611888014837156719297889936873978269639148030371875424076650773200991906280078231052810071998368771270700121683482872928741143178741316321280000000000) * (6967337301152924219474470542934467282073924720197224024920501729691242713535204682923831944875625491796795350159702154379076312154723688631774478336000000000000000000000 : Int) = (14035002485861434099871003432210303136752630514941737412761258170002792728537069421049733759162691524036746021526949742900717195115769070099073081002302743826601074479711 : Int) * 142691067927611888014837156719297889936873978269639148030371875424076650773200991906280078231052810071998368771270700121683482872928741143178741316321280000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) + ((q11EdgeS004G012082F00LogK : Rat) * L2.lo)) = N3.frac (14035002485861434099871003432210303136752630514941737412761258170002792728537069421049733759162691524036746021526949742900717195115769070099073081002302743826601074479711) (6967337301152924219474470542934467282073924720197224024920501729691242713535204682923831944875625491796795350159702154379076312154723688631774478336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20482217027786800703541845488645393425441645898198911645008040187589624960895569610124490560844215836235105905757517680980146432948017432 : Int) * 9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000 + (840404421515952828257115638440302873931486150750099399765152296954343428332660146782404573562813208199731029224265865535272440216978585449997 : Int) * 314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375) * (237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000 : Int) = (-15468138941488808483240540533844055727063377226785309289850999403630641437314872960009169468805015793204457848183094696997686669125097805964111062818674680758109 : Int) * 314908539016384964678518697787304403439767755594917437576053056572442010279720666339598813470541602755932631462404881196122149936474609375 * 9265653761533239481482932254499862982913894692833710911063108793771211089168895578329875209808624030649244725407188319589836550190177996310307877683200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) = N3.frac (-15468138941488808483240540533844055727063377226785309289850999403630641437314872960009169468805015793204457848183094696997686669125097805964111062818674680758109) (237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1030273509539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15468138941488808483240540533844055727063377226785309289850999403630641437314872960009169468805015793204457848183094696997686669125097805964111062818674680758109 : Int) * 1030273509539 + (1 : Int) * 237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000) * (237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000 : Int) = (-15468138941257978083017562241544902155100329977416461517500622201589592794628669006685155205518589351200595585869425726824204067610753699980389774319474680758109 : Int) * 237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000 * 1030273509539 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) + ((q11EdgeS004G012082F00LogUp - q11EdgeS004G012082F00LogDown) / q11EdgeS004G012082F00LogDown)) = N3.frac (-15468138941257978083017562241544902155100329977416461517500622201589592794628669006685155205518589351200595585869425726824204067610753699980389774319474680758109) (237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2322445767050974739824823514311489094024641573399074674973500576563747571178401560974610648291875163932265116719900718126358770718241229543924826112000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15468138941257978083017562241544902155100329977416461517500622201589592794628669006685155205518589351200595585869425726824204067610753699980389774319474680758109 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000) * (2322445767050974739824823514311489094024641573399074674973500576563747571178401560974610648291875163932265116719900718126358770718241229543924826112000000000000000000000 : Int) = (4678334161956065570179109157772146535778570547359168506895527165051982474331196459758446671396310445541858349262498980460261857475598271127452654285944121888968649565323 : Int) * 237818446546019813358061927865496483228123297116065246717286459040127751288668319843800130385088016786663947952117833536139138121547901905297902193868800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) + ((q11EdgeS004G012082F00LogUp - q11EdgeS004G012082F00LogDown) / q11EdgeS004G012082F00LogDown)) + ((q11EdgeS004G012082F00LogK : Rat) * L2.hi)) = N3.frac (4678334161956065570179109157772146535778570547359168506895527165051982474331196459758446671396310445541858349262498980460261857475598271127452654285944121888968649565323) (2322445767050974739824823514311489094024641573399074674973500576563747571178401560974610648291875163932265116719900718126358770718241229543924826112000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6967337301152924219474470542934467282073924720197224024920501729691242713535204682923831944875625491796795350159702154379076312154723688631774478336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2214855943104 : Int) * 6967337301152924219474470542934467282073924720197224024920501729691242713535204682923831944875625491796795350159702154379076312154723688631774478336000000000000000000000 ≤ (14035002485861434099871003432210303136752630514941737412761258170002792728537069421049733759162691524036746021526949742900717195115769070099073081002302743826601074479711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 973794079348797749846815743609378934356857908625108229388908402945812392165597723284473787505867764539416715902594277735413277687187285706494874193282490577653896052736 rfl
  have hInt115 : (14035002485861434099871003432210303136752630514941737412761258170002792728537069421049733759162691524036746021526949742900717195115769070099073081002302743826601074479711 : Int) * 1099511627776 < ((2214855943104 : Int)+1) * 6967337301152924219474470542934467282073924720197224024920501729691242713535204682923831944875625491796795350159702154379076312154723688631774478336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5993543221804126469627654799325088347717066811572115795531593326745430321369606959639358157369757727257378634257107876643663034467536402925279604142717509422346103947263 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) + ((q11EdgeS004G012082F00LogK : Rat) * L2.lo))) = N3.frac (2214855943104) 1099511627776 := root129_rdn_cert (2214855943104 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2322445767050974739824823514311489094024641573399074674973500576563747571178401560974610648291875163932265116719900718126358770718241229543924826112000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2214855943106 : Int)-1) * 2322445767050974739824823514311489094024641573399074674973500576563747571178401560974610648291875163932265116719900718126358770718241229543924826112000000000000000000000 < (4678334161956065570179109157772146535778570547359168506895527165051982474331196459758446671396310445541858349262498980460261857475598271127452654285944121888968649565323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 480675279980386651087597184625993864932043361822593231571483092226250867832749049569653258236940510077973951679808917461732598392440912793314057358871821400806573211647 rfl
  have hInt119 : (4678334161956065570179109157772146535778570547359168506895527165051982474331196459758446671396310445541858349262498980460261857475598271127452654285944121888968649565323 : Int) * 1099511627776 ≤ (2214855943106 : Int) * 2322445767050974739824823514311489094024641573399074674973500576563747571178401560974610648291875163932265116719900718126358770718241229543924826112000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1841770487070588088737226329685495229092598211576481443402017484337496703345652511404957390054934653854291165040091800664626172325800316750610768753128178599193426788352 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) + ((q11EdgeS004G012082F00LogUp - q11EdgeS004G012082F00LogDown) / q11EdgeS004G012082F00LogDown)) + ((q11EdgeS004G012082F00LogK : Rat) * L2.hi))) = N3.frac (2214855943106) 1099511627776 := root129_rup_cert (2214855943106 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082F00LogPositive.lo = N3.frac (34607124111) (17179869184) := rfl
  have hBridge122 : q11EdgeS004G012082F00LogPositive.hi = N3.frac (1107427971553) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2214855943104 : Int) * 17179869184 = (34607124111 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) + ((q11EdgeS004G012082F00LogK : Rat) * L2.lo))) = q11EdgeS004G012082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2214855943106 : Int) * 549755813888 = (1107427971553 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082F00LogY * q11EdgeS004G012082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F00LogY) * q11EdgeS004G012082F00LogP6) / ((1 : Rat) - (q11EdgeS004G012082F00LogY ^ 2))))) + ((q11EdgeS004G012082F00LogUp - q11EdgeS004G012082F00LogDown) / q11EdgeS004G012082F00LogDown)) + ((q11EdgeS004G012082F00LogK : Rat) * L2.hi))) = q11EdgeS004G012082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082F00LogValue : QI := ⟨((34607124111 : Rat) / 17179869184), ((1107427971553 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082F00LogValue_exact : logI q11EdgeS004G012082F00LogArgument = q11EdgeS004G012082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082F00LogArgument q11EdgeS004G012082F00LogK q11EdgeS004G012082F00LogPositive q11EdgeS004G012082F00LogValue q11EdgeS004G012082F00LogK_exact q11EdgeS004G012082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F00LogArgument = N3.frac (231484013108831408835668236010482010408087641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (231484013108831408835668236010482010408087641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 231484013108831408835668236010482010408087640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F00LogPositive.lo = N3.frac (34607124111) (17179869184) := rfl
  have hBridge10 : q11EdgeS004G012082F00LogPositive.hi = N3.frac (1107427971553) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G012082F00LogValue.lo = N3.frac (34607124111) (17179869184) := rfl
  have hBridge12 : q11EdgeS004G012082F00LogValue.hi = N3.frac (1107427971553) (549755813888) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34607124111 : Int) * 17179869184 = (34607124111 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS004G012082F00LogPositive.lo = q11EdgeS004G012082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1107427971553 : Int) * 549755813888 = (1107427971553 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G012082F00LogPositive.hi = q11EdgeS004G012082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082F00AtanMagnitude : Rat := ((14726833039907302131621 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082F00AtanReduced : Rat := ((3821570583350000000000 : Rat) / 14726833039907302131621)
def q11EdgeS004G012082F00AtanRatio : Rat := ((559449293492697868379 : Rat) / 62728902742979208526484)
def q11EdgeS004G012082F00AtanDown : Rat := ((306438189 : Rat) / 34359738368)
def q11EdgeS004G012082F00AtanUp : Rat := ((9806022049 : Rat) / 1099511627776)
def q11EdgeS004G012082F00AtanIndex : Nat := 1
theorem q11EdgeS004G012082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082F00AtanArgument = q11EdgeS004G012082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082F00AtanArgument = N3.frac (14726833039907302131621) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (14726833039907302131621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14726833039907302131621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082F00AtanMagnitude = N3.frac (14726833039907302131621) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14726833039907302131621 : Int) * 3821570583350000000000 = (14726833039907302131621 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082F00AtanArgument = q11EdgeS004G012082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082F00AtanMagnitude = q11EdgeS004G012082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G012082F00AtanMagnitude = N3.frac (14726833039907302131621) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (14726833039907302131621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10905262456557302131620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (14726833039907302131621 : Int) = (3821570583350000000000 : Int) * 1 * (14726833039907302131621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082F00AtanMagnitude) = N3.frac (3821570583350000000000) (14726833039907302131621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082F00AtanReduced = N3.frac (3821570583350000000000) (14726833039907302131621) := rfl
  have hInt14 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 14726833039907302131621 = (3821570583350000000000 : Int) * 14726833039907302131621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082F00AtanMagnitude) = q11EdgeS004G012082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082F00AtanIndex_exact : atIdx q11EdgeS004G012082F00AtanReduced = q11EdgeS004G012082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G012082F00AtanReduced = N3.frac (3821570583350000000000) (14726833039907302131621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (14726833039907302131621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14726833039907302131620 rfl
  have hInt12 : (1 : Int) * 14726833039907302131621 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15845731626892697868379 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (14726833039907302131621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14726833039907302131620 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (3821570583350000000000 : Int) * 8 < (3 : Int) * 14726833039907302131621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13607934452921906394862 rfl
  have hBridge25 : q11EdgeS004G012082F00AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G012082F00AtanIndex]
theorem q11EdgeS004G012082F00AtanRatio_exact : (q11EdgeS004G012082F00AtanReduced - (q11EdgeS004G012082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082F00AtanReduced * ((q11EdgeS004G012082F00AtanIndex : Rat) / 4)) = q11EdgeS004G012082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G012082F00AtanReduced = N3.frac (3821570583350000000000) (14726833039907302131621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G012082F00AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082F00AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G012082F00AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58907332159629208526484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 4 - (1 : Int) * 14726833039907302131621) * (58907332159629208526484 : Int) = (559449293492697868379 : Int) * 14726833039907302131621 * 4 := rfl
  have hBridge16 : (q11EdgeS004G012082F00AtanReduced - ((q11EdgeS004G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (559449293492697868379) (58907332159629208526484) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (1 : Int) * (14726833039907302131621 : Int) = (955392645837500000000 : Int) * 14726833039907302131621 * 4 := rfl
  have hBridge22 : (q11EdgeS004G012082F00AtanReduced * ((q11EdgeS004G012082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (955392645837500000000) (14726833039907302131621) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 14726833039907302131621 + (955392645837500000000 : Int) * 1) * (14726833039907302131621 : Int) = (15682225685744802131621 : Int) * 1 * 14726833039907302131621 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082F00AtanReduced * ((q11EdgeS004G012082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (15682225685744802131621) (14726833039907302131621) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (58907332159629208526484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (14726833039907302131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (62728902742979208526484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15682225685744802131621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (559449293492697868379 : Int) * 14726833039907302131621 * (62728902742979208526484 : Int) = (559449293492697868379 : Int) * 58907332159629208526484 * (15682225685744802131621 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082F00AtanReduced - ((q11EdgeS004G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F00AtanReduced * ((q11EdgeS004G012082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (559449293492697868379) (62728902742979208526484) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082F00AtanRatio = N3.frac (559449293492697868379) (62728902742979208526484) := rfl
  have hInt35 : (62728902742979208526484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (62728902742979208526484 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (559449293492697868379 : Int) * 62728902742979208526484 = (559449293492697868379 : Int) * 62728902742979208526484 := rfl
  have hBridge38 : ((q11EdgeS004G012082F00AtanReduced - ((q11EdgeS004G012082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F00AtanReduced * ((q11EdgeS004G012082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082F00AtanDown_exact : rdn q11EdgeS004G012082F00AtanRatio = q11EdgeS004G012082F00AtanDown := by
  have hBridge1 : q11EdgeS004G012082F00AtanRatio = N3.frac (559449293492697868379) (62728902742979208526484) := rfl
  have hInt2 : 0 < (62728902742979208526484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (9806022048 : Int) * 62728902742979208526484 ≤ (559449293492697868379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1787601614867992575872 rfl
  have hInt4 : (559449293492697868379 : Int) * 1099511627776 < ((9806022048 : Int)+1) * 62728902742979208526484 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60941301128111215950611 rfl
  have hBridge5 : (rdn q11EdgeS004G012082F00AtanRatio) = N3.frac (9806022048) 1099511627776 := root129_rdn_cert (9806022048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9806022048 : Int) * 34359738368 = (306438189 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082F00AtanRatio) = q11EdgeS004G012082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082F00AtanUp_exact : rup q11EdgeS004G012082F00AtanRatio = q11EdgeS004G012082F00AtanUp := by
  have hBridge1 : q11EdgeS004G012082F00AtanRatio = N3.frac (559449293492697868379) (62728902742979208526484) := rfl
  have hInt2 : 0 < (62728902742979208526484 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((9806022049 : Int)-1) * 62728902742979208526484 < (559449293492697868379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1787601614867992575871 rfl
  have hInt4 : (559449293492697868379 : Int) * 1099511627776 ≤ (9806022049 : Int) * 62728902742979208526484 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60941301128111215950612 rfl
  have hBridge5 : (rup q11EdgeS004G012082F00AtanRatio) = N3.frac (9806022049) 1099511627776 := root129_rup_cert (9806022049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F00AtanUp = N3.frac (9806022049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9806022049 : Int) * 1099511627776 = (9806022049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082F00AtanRatio) = q11EdgeS004G012082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082F00AtanH0 : Rat := ((882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733 : Rat) / (385 * 2 ^ 350))
def q11EdgeS004G012082F00AtanH1 : Rat := ((747891831401232567335959580440675835979060830056244381875749492401991716776615011121801 : Rat) / (1155 * 2 ^ 280))
def q11EdgeS004G012082F00AtanH2 : Rat := ((126696652762116134204621108886401857562938513991968527720584312693 : Rat) / (385 * 2 ^ 210))
def q11EdgeS004G012082F00AtanH3 : Rat := ((15330813893685142672653641939842156624379511 : Rat) / (77 * 2 ^ 140))
def q11EdgeS004G012082F00AtanH4 : Rat := ((12985662688618425940175 : Rat) / (99 * 2 ^ 70))
def q11EdgeS004G012082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F00AtanP1 : Rat := ((93904363677599721 : Rat) / (1 * 2 ^ 70))
def q11EdgeS004G012082F00AtanP2 : Rat := ((8818029517694909798106827899277841 : Rat) / (1 * 2 ^ 140))
def q11EdgeS004G012082F00AtanP3 : Rat := ((828051450749432073893515722149666731865964163082361 : Rat) / (1 * 2 ^ 210))
def q11EdgeS004G012082F00AtanP4 : Rat := ((77757644574938723512199937897647082155892863870436352541649313621281 : Rat) / (1 * 2 ^ 280))
def q11EdgeS004G012082F00AtanP5 : Rat := ((7301782134878584865041900540880926464320775503296123281965662395472831338624505262601 : Rat) / (1 * 2 ^ 350))
def q11EdgeS004G012082F00AtanP6 : Rat := ((685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS004G012082F00AtanH6_exact : hsum (-q11EdgeS004G012082F00AtanDown ^ 2) 6 0 = q11EdgeS004G012082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge8 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (-93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082F00AtanH5_exact : hsum (-q11EdgeS004G012082F00AtanDown ^ 2) 5 1 = q11EdgeS004G012082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge8 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (-93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-93904363677599721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH6)) = q11EdgeS004G012082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F00AtanDown ^ 2) 5 0 q11EdgeS004G012082F00AtanH6 q11EdgeS004G012082F00AtanH5 q11EdgeS004G012082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_25ca80167f573fe0 : q11EdgeS004G012082F00AtanH4 = N3.frac (12985662688618425940175) (((99 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanH4_exact : hsum (-q11EdgeS004G012082F00AtanDown ^ 2) 4 2 = q11EdgeS004G012082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge8 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (-93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F00AtanH4 = N3.frac (12985662688618425940175) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_25ca80167f573fe0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-93904363677599721 : Int) * (1 : Int) * (((11 * 2 ^ 70 : Nat) : Int) : Int) = (-93904363677599721 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH5) = N3.frac (-93904363677599721) (((11 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 70 : Nat) : Int) + (-93904363677599721 : Int) * 9) * (((99 * 2 ^ 70 : Nat) : Int) : Int) = (12985662688618425940175 : Int) * 9 * ((11 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH5)) = N3.frac (12985662688618425940175) (((99 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (12985662688618425940175 : Int) * ((99 * 2 ^ 70 : Nat) : Int) = (12985662688618425940175 : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH5)) = q11EdgeS004G012082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F00AtanDown ^ 2) 4 1 q11EdgeS004G012082F00AtanH5 q11EdgeS004G012082F00AtanH4 q11EdgeS004G012082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b110f18f9a1e0c98 : q11EdgeS004G012082F00AtanH3 = N3.frac (15330813893685142672653641939842156624379511) (((77 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanH3_exact : hsum (-q11EdgeS004G012082F00AtanDown ^ 2) 3 3 = q11EdgeS004G012082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge8 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (-93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F00AtanH3 = N3.frac (15330813893685142672653641939842156624379511) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b110f18f9a1e0c98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F00AtanH4 = N3.frac (12985662688618425940175) (((99 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_25ca80167f573fe0
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-93904363677599721 : Int) * (12985662688618425940175 : Int) * (((11 * 2 ^ 140 : Nat) : Int) : Int) = (-135490043522962450309196086227415854575 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((99 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH4) = N3.frac (-135490043522962450309196086227415854575) (((11 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 140 : Nat) : Int) + (-135490043522962450309196086227415854575 : Int) * 7) * (((77 * 2 ^ 140 : Nat) : Int) : Int) = (15330813893685142672653641939842156624379511 : Int) * 7 * ((11 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH4)) = N3.frac (15330813893685142672653641939842156624379511) (((77 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15330813893685142672653641939842156624379511 : Int) * ((77 * 2 ^ 140 : Nat) : Int) = (15330813893685142672653641939842156624379511 : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH4)) = q11EdgeS004G012082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F00AtanDown ^ 2) 3 2 q11EdgeS004G012082F00AtanH4 q11EdgeS004G012082F00AtanH3 q11EdgeS004G012082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e8b0bbae98f84cf4 : q11EdgeS004G012082F00AtanH2 = N3.frac (126696652762116134204621108886401857562938513991968527720584312693) (((385 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanH2_exact : hsum (-q11EdgeS004G012082F00AtanDown ^ 2) 2 4 = q11EdgeS004G012082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge8 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (-93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F00AtanH2 = N3.frac (126696652762116134204621108886401857562938513991968527720584312693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e8b0bbae98f84cf4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F00AtanH3 = N3.frac (15330813893685142672653641939842156624379511) (((77 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b110f18f9a1e0c98
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-93904363677599721 : Int) * (15330813893685142672653641939842156624379511 : Int) * (((77 * 2 ^ 210 : Nat) : Int) : Int) = (-1439630323346208262303634102826264146429532363424351451716431 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((77 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH3) = N3.frac (-1439630323346208262303634102826264146429532363424351451716431) (((77 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 210 : Nat) : Int) + (-1439630323346208262303634102826264146429532363424351451716431 : Int) * 5) * (((385 * 2 ^ 210 : Nat) : Int) : Int) = (126696652762116134204621108886401857562938513991968527720584312693 : Int) * 5 * ((77 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH3)) = N3.frac (126696652762116134204621108886401857562938513991968527720584312693) (((385 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (126696652762116134204621108886401857562938513991968527720584312693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) = (126696652762116134204621108886401857562938513991968527720584312693 : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH3)) = q11EdgeS004G012082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F00AtanDown ^ 2) 2 3 q11EdgeS004G012082F00AtanH3 q11EdgeS004G012082F00AtanH2 q11EdgeS004G012082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b22d54b4d6bf00e7 : q11EdgeS004G012082F00AtanH1 = N3.frac (747891831401232567335959580440675835979060830056244381875749492401991716776615011121801) (((1155 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanH1_exact : hsum (-q11EdgeS004G012082F00AtanDown ^ 2) 1 5 = q11EdgeS004G012082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge8 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (-93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F00AtanH1 = N3.frac (747891831401232567335959580440675835979060830056244381875749492401991716776615011121801) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b22d54b4d6bf00e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F00AtanH2 = N3.frac (126696652762116134204621108886401857562938513991968527720584312693) (((385 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_e8b0bbae98f84cf4
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-93904363677599721 : Int) * (126696652762116134204621108886401857562938513991968527720584312693 : Int) * (((385 * 2 ^ 280 : Nat) : Int) : Int) = (-11897368557708322677751228792981026088600992943111268732761782495477675796753558653 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((385 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH2) = N3.frac (-11897368557708322677751228792981026088600992943111268732761782495477675796753558653) (((385 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 280 : Nat) : Int) + (-11897368557708322677751228792981026088600992943111268732761782495477675796753558653 : Int) * 3) * (((1155 * 2 ^ 280 : Nat) : Int) : Int) = (747891831401232567335959580440675835979060830056244381875749492401991716776615011121801 : Int) * 3 * ((385 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH2)) = N3.frac (747891831401232567335959580440675835979060830056244381875749492401991716776615011121801) (((1155 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (747891831401232567335959580440675835979060830056244381875749492401991716776615011121801 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) = (747891831401232567335959580440675835979060830056244381875749492401991716776615011121801 : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH2)) = q11EdgeS004G012082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F00AtanDown ^ 2) 1 4 q11EdgeS004G012082F00AtanH2 q11EdgeS004G012082F00AtanH1 q11EdgeS004G012082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b75a04f3656f213a : q11EdgeS004G012082F00AtanH0 = N3.frac (882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733) (((385 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanH0_exact : hsum (-q11EdgeS004G012082F00AtanDown ^ 2) 0 6 = q11EdgeS004G012082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt2 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge8 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (-93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F00AtanH0 = N3.frac (882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_b75a04f3656f213a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F00AtanH1 = N3.frac (747891831401232567335959580440675835979060830056244381875749492401991716776615011121801) (((1155 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_b22d54b4d6bf00e7
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-93904363677599721 : Int) * (747891831401232567335959580440675835979060830056244381875749492401991716776615011121801 : Int) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (-23410102175802479315397372692662949546995064031845421046836869566135894937555217682591996392769084872507 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1155 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH1) = N3.frac (-23410102175802479315397372692662949546995064031845421046836869566135894937555217682591996392769084872507) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 350 : Nat) : Int) + (-23410102175802479315397372692662949546995064031845421046836869566135894937555217682591996392769084872507 : Int) * 1) * (((385 * 2 ^ 350 : Nat) : Int) : Int) = (882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733 : Int) * 1 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH1)) = N3.frac (882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733) (((385 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733 : Int) * ((385 * 2 ^ 350 : Nat) : Int) = (882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733 : Int) * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F00AtanDown ^ 2)) * q11EdgeS004G012082F00AtanH1)) = q11EdgeS004G012082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F00AtanDown ^ 2) 0 5 q11EdgeS004G012082F00AtanH1 q11EdgeS004G012082F00AtanH0 q11EdgeS004G012082F00AtanH1_exact hBridge33
theorem q11EdgeS004G012082F00AtanP0_exact : (q11EdgeS004G012082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fd6bcade4a338577 : q11EdgeS004G012082F00AtanP1 = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanP1_exact : (q11EdgeS004G012082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G012082F00AtanP1 = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fd6bcade4a338577
  have hBridge2 : q11EdgeS004G012082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge10 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (93904363677599721 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F00AtanP0 * (q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93904363677599721 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (93904363677599721 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F00AtanP0 * (q11EdgeS004G012082F00AtanDown ^ 2)) = q11EdgeS004G012082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00AtanDown ^ 2) 0 q11EdgeS004G012082F00AtanP0 q11EdgeS004G012082F00AtanP1 q11EdgeS004G012082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b797a3d75476f794 : q11EdgeS004G012082F00AtanP2 = N3.frac (8818029517694909798106827899277841) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanP2_exact : (q11EdgeS004G012082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G012082F00AtanP2 = N3.frac (8818029517694909798106827899277841) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b797a3d75476f794
  have hBridge2 : q11EdgeS004G012082F00AtanP1 = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_fd6bcade4a338577
  have hBridge3 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge10 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93904363677599721 : Int) * (93904363677599721 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (8818029517694909798106827899277841 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F00AtanP1 * (q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (8818029517694909798106827899277841) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8818029517694909798106827899277841 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (8818029517694909798106827899277841 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F00AtanP1 * (q11EdgeS004G012082F00AtanDown ^ 2)) = q11EdgeS004G012082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00AtanDown ^ 2) 1 q11EdgeS004G012082F00AtanP1 q11EdgeS004G012082F00AtanP2 q11EdgeS004G012082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f3ce43ebb6618fd : q11EdgeS004G012082F00AtanP3 = N3.frac (828051450749432073893515722149666731865964163082361) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanP3_exact : (q11EdgeS004G012082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G012082F00AtanP3 = N3.frac (828051450749432073893515722149666731865964163082361) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_7f3ce43ebb6618fd
  have hBridge2 : q11EdgeS004G012082F00AtanP2 = N3.frac (8818029517694909798106827899277841) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_b797a3d75476f794
  have hBridge3 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge10 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8818029517694909798106827899277841 : Int) * (93904363677599721 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (828051450749432073893515722149666731865964163082361 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F00AtanP2 * (q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (828051450749432073893515722149666731865964163082361) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (828051450749432073893515722149666731865964163082361 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (828051450749432073893515722149666731865964163082361 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F00AtanP2 * (q11EdgeS004G012082F00AtanDown ^ 2)) = q11EdgeS004G012082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00AtanDown ^ 2) 2 q11EdgeS004G012082F00AtanP2 q11EdgeS004G012082F00AtanP3 q11EdgeS004G012082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_06c4e041111ef429 : q11EdgeS004G012082F00AtanP4 = N3.frac (77757644574938723512199937897647082155892863870436352541649313621281) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanP4_exact : (q11EdgeS004G012082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G012082F00AtanP4 = N3.frac (77757644574938723512199937897647082155892863870436352541649313621281) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_06c4e041111ef429
  have hBridge2 : q11EdgeS004G012082F00AtanP3 = N3.frac (828051450749432073893515722149666731865964163082361) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_7f3ce43ebb6618fd
  have hBridge3 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge10 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (828051450749432073893515722149666731865964163082361 : Int) * (93904363677599721 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (77757644574938723512199937897647082155892863870436352541649313621281 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F00AtanP3 * (q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (77757644574938723512199937897647082155892863870436352541649313621281) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (77757644574938723512199937897647082155892863870436352541649313621281 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (77757644574938723512199937897647082155892863870436352541649313621281 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F00AtanP3 * (q11EdgeS004G012082F00AtanDown ^ 2)) = q11EdgeS004G012082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00AtanDown ^ 2) 3 q11EdgeS004G012082F00AtanP3 q11EdgeS004G012082F00AtanP4 q11EdgeS004G012082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_41e0f7c4283bed96 : q11EdgeS004G012082F00AtanP5 = N3.frac (7301782134878584865041900540880926464320775503296123281965662395472831338624505262601) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanP5_exact : (q11EdgeS004G012082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G012082F00AtanP5 = N3.frac (7301782134878584865041900540880926464320775503296123281965662395472831338624505262601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_41e0f7c4283bed96
  have hBridge2 : q11EdgeS004G012082F00AtanP4 = N3.frac (77757644574938723512199937897647082155892863870436352541649313621281) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_06c4e041111ef429
  have hBridge3 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge10 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (77757644574938723512199937897647082155892863870436352541649313621281 : Int) * (93904363677599721 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (7301782134878584865041900540880926464320775503296123281965662395472831338624505262601 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F00AtanP4 * (q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (7301782134878584865041900540880926464320775503296123281965662395472831338624505262601) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7301782134878584865041900540880926464320775503296123281965662395472831338624505262601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (7301782134878584865041900540880926464320775503296123281965662395472831338624505262601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F00AtanP4 * (q11EdgeS004G012082F00AtanDown ^ 2)) = q11EdgeS004G012082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00AtanDown ^ 2) 4 q11EdgeS004G012082F00AtanP4 q11EdgeS004G012082F00AtanP5 q11EdgeS004G012082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c78cc5df7e1fb176 : q11EdgeS004G012082F00AtanP6 = N3.frac (685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanP6_exact : (q11EdgeS004G012082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G012082F00AtanP6 = N3.frac (685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_c78cc5df7e1fb176
  have hBridge2 : q11EdgeS004G012082F00AtanP5 = N3.frac (7301782134878584865041900540880926464320775503296123281965662395472831338624505262601) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_41e0f7c4283bed96
  have hBridge3 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hInt4 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (306438189 : Int) * (306438189 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (93904363677599721 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F00AtanDown ^ 2) = (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanDown) := pow_two q11EdgeS004G012082F00AtanDown
  have hBridge10 : (q11EdgeS004G012082F00AtanDown ^ 2) = N3.frac (93904363677599721) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7301782134878584865041900540880926464320775503296123281965662395472831338624505262601 : Int) * (93904363677599721 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F00AtanP5 * (q11EdgeS004G012082F00AtanDown ^ 2)) = N3.frac (685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F00AtanP5 * (q11EdgeS004G012082F00AtanDown ^ 2)) = q11EdgeS004G012082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F00AtanDown ^ 2) 5 q11EdgeS004G012082F00AtanP5 q11EdgeS004G012082F00AtanP6 q11EdgeS004G012082F00AtanP5_exact hBridge19
def q11EdgeS004G012082F00AtanSeries : QI := ⟨((4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379 : Rat) / (5005 * 2 ^ 455)), ((4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349 : Rat) / (5005 * 2 ^ 455))⟩
def q11EdgeS004G012082F00AtanShifted : QI := ⟨((11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523 : Rat) / (477313995361328125 * 2 ^ 455)), ((11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G012082F00AtanPositive : QI := ⟨((58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179 : Rat) / (477313995361328125 * 2 ^ 455)), ((58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717 : Rat) / (477313995361328125 * 2 ^ 455))⟩
def q11EdgeS004G012082F00AtanValue : QI := ⟨((1447946175443 : Rat) / 1099511627776), ((1447946175445 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_df246a54602ece37 : q11EdgeS004G012082F00AtanSeries.lo = N3.frac (4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_017ed0e60bfd05f1 : q11EdgeS004G012082F00AtanSeries.hi = N3.frac (4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349) (((5005 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanSeries_exact : atser q11EdgeS004G012082F00AtanRatio = q11EdgeS004G012082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082F00AtanRatio q11EdgeS004G012082F00AtanDown q11EdgeS004G012082F00AtanUp q11EdgeS004G012082F00AtanH0 q11EdgeS004G012082F00AtanP6 q11EdgeS004G012082F00AtanSeries
    q11EdgeS004G012082F00AtanDown_exact q11EdgeS004G012082F00AtanUp_exact q11EdgeS004G012082F00AtanH0_exact q11EdgeS004G012082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F00AtanDown = N3.frac (306438189) (34359738368) := rfl
  have hBridge5 : q11EdgeS004G012082F00AtanUp = N3.frac (9806022049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082F00AtanH0 = N3.frac (882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733) (((385 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_b75a04f3656f213a
  have hBridge7 : q11EdgeS004G012082F00AtanP6 = N3.frac (685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_c78cc5df7e1fb176
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (34359738368 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34359738367 rfl
  have hInt10 : (0 : Int) * 34359738368 ≤ (306438189 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 306438189 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G012082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (306438189 : Int) * (882973557054001729490850647318610809257130525765756387217924866294399171399129095889274550951005620238657733 : Int) * (((385 * 2 ^ 385 : Nat) : Int) : Int) = (270576817758516465188044164433792802384579513652276225514243644365322822926649716321516637917214389994756023491365537 : Int) * 34359738368 * ((385 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanH0) = N3.frac (270576817758516465188044164433792802384579513652276225514243644365322822926649716321516637917214389994756023491365537) (((385 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (306438189 : Int) * (685669205088239131489714112027993318292549517748300792699542631361467481412553641006715917864469334321 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (210115229460309584652640864617601389761669446411612652742112265082702699386454099615454162707860730255362784669 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanP6) = N3.frac (210115229460309584652640864617601389761669446411612652742112265082702699386454099615454162707860730255362784669) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (210115229460309584652640864617601389761669446411612652742112265082702699386454099615454162707860730255362784669 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (210115229460309584652640864617601389761669446411612652742112265082702699386454099615454162707860730255362784669 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanP6) / (13 : Rat)) = N3.frac (210115229460309584652640864617601389761669446411612652742112265082702699386454099615454162707860730255362784669) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((270576817758516465188044164433792802384579513652276225514243644365322822926649716321516637917214389994756023491365537 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (210115229460309584652640864617601389761669446411612652742112265082702699386454099615454162707860730255362784669 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanH0) - ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanP6) / (13 : Rat))) = N3.frac (4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((270576817758516465188044164433792802384579513652276225514243644365322822926649716321516637917214389994756023491365537 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (210115229460309584652640864617601389761669446411612652742112265082702699386454099615454162707860730255362784669 : Int) * ((385 * 2 ^ 385 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (4152729409479125669187267018032613605749763379845641627448853506988807800477420267742957049555915849451682290303464265324984638729120180509 : Int) * ((385 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanH0) + ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanP6) / (13 : Rat))) = N3.frac (4152729409479125669187267018032613605749763379845641627448853506988807800477420267742957049555915849451682290303464265324984638729120180509) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((9806022049 : Int) * 34359738368 - (306438189 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := rfl
  have hBridge43 : (q11EdgeS004G012082F00AtanUp - q11EdgeS004G012082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((4152729409479125669187267018032613605749763379845641627448853506988807800477420267742957049555915849451682290303464265324984638729120180509 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 455 : Nat) : Int)) * (((5005 * 2 ^ 455 : Nat) : Int) : Int) = (4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanH0) + ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F00AtanUp - q11EdgeS004G012082F00AtanDown)) = N3.frac (4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349) (((5005 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G012082F00AtanSeries.lo = N3.frac (4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_df246a54602ece37
  have hBridge52 : q11EdgeS004G012082F00AtanSeries.hi = N3.frac (4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_017ed0e60bfd05f1
  have hInt53 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanH0) - ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanP6) / (13 : Rat))) = q11EdgeS004G012082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) = (4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanH0) + ((q11EdgeS004G012082F00AtanDown * q11EdgeS004G012082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F00AtanUp - q11EdgeS004G012082F00AtanDown)) = q11EdgeS004G012082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_66da3374aa41241d : q11EdgeS004G012082F00AtanShifted.lo = N3.frac (11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44a8cd2b5a769d99 : q11EdgeS004G012082F00AtanShifted.hi = N3.frac (11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanShifted_exact : atanS q11EdgeS004G012082F00AtanReduced = q11EdgeS004G012082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082F00AtanReduced q11EdgeS004G012082F00AtanRatio q11EdgeS004G012082F00AtanIndex q11EdgeS004G012082F00AtanSeries q11EdgeS004G012082F00AtanShifted
    q11EdgeS004G012082F00AtanIndex_exact q11EdgeS004G012082F00AtanRatio_exact q11EdgeS004G012082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082F00AtanSeries.lo = N3.frac (4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_df246a54602ece37
  have hBridge9 : q11EdgeS004G012082F00AtanSeries.hi = N3.frac (4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349) (((5005 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_017ed0e60bfd05f1
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (4152729409479125669187266856243886921311383197312175871895783390503334063535677656316512935874837321882025586403758980272222342099775985379 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G012082F00AtanSeries.lo) = N3.frac (11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 455 : Nat) : Int) + (4152729409902624565033051880465168628687877818801310803543090627311325204682015593840587550145365065227781490388225099396695602993158744349 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G012082F00AtanSeries.hi) = N3.frac (11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082F00AtanShifted.lo = N3.frac (11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_66da3374aa41241d
  have hBridge21 : q11EdgeS004G012082F00AtanShifted.hi = N3.frac (11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_44a8cd2b5a769d99
  have hInt22 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G012082F00AtanSeries.lo) = q11EdgeS004G012082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G012082F00AtanSeries.hi) = q11EdgeS004G012082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_80ace8afad00ad89 : q11EdgeS004G012082F00AtanPositive.lo = N3.frac (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bb31db90d8e67342 : q11EdgeS004G012082F00AtanPositive.hi = N3.frac (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS004G012082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F00AtanPositive_exact : atanP q11EdgeS004G012082F00AtanMagnitude = q11EdgeS004G012082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082F00AtanMagnitude q11EdgeS004G012082F00AtanReduced q11EdgeS004G012082F00AtanShifted q11EdgeS004G012082F00AtanPositive
    q11EdgeS004G012082F00AtanReduced_exact q11EdgeS004G012082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F00AtanMagnitude = N3.frac (14726833039907302131621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (14726833039907302131621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10905262456557302131620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082F00AtanShifted.lo = N3.frac (11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_66da3374aa41241d
  have hBridge24 : q11EdgeS004G012082F00AtanShifted.hi = N3.frac (11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_44a8cd2b5a769d99
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (11274821696089648245525830671470288575759841832293857177189457073231521892925101973795712938819381566154536652157991452035000045216501417498861259645312141 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F00AtanShifted.hi) = N3.frac (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) - (11274821696049260243437563445738748191076277433522582860265939766004440782407237202913083151246095296533151271084707579391894818263275376903551123386737523 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) = (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F00AtanShifted.lo) = N3.frac (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082F00AtanPositive.lo = N3.frac (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_80ace8afad00ad89
  have hBridge46 : q11EdgeS004G012082F00AtanPositive.hi = N3.frac (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bb31db90d8e67342
  have hInt47 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F00AtanShifted.hi) = q11EdgeS004G012082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) = (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F00AtanShifted.lo) = q11EdgeS004G012082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082F00AtanValue_exact : atanI q11EdgeS004G012082F00AtanArgument = q11EdgeS004G012082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082F00AtanArgument q11EdgeS004G012082F00AtanMagnitude q11EdgeS004G012082F00AtanPositive q11EdgeS004G012082F00AtanValue
    q11EdgeS004G012082F00AtanMagnitude_exact q11EdgeS004G012082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F00AtanArgument = N3.frac (14726833039907302131621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (14726833039907302131621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14726833039907302131621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F00AtanPositive.lo = N3.frac (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_80ace8afad00ad89
  have hBridge10 : q11EdgeS004G012082F00AtanPositive.hi = N3.frac (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717) (((477313995361328125 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_bb31db90d8e67342
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1447946175443 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) ≤ (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1320659415557331754872058342279321212290936881697500174271707709320837537538604906569593555956838006411512774680863421701842268079795454127209280809467904 rfl
  have hInt13 : (58479653028893488605638056388662220699218930772858599774018510664644805004073510449531484368987409245008731989615112647098972592321142771585480938896696179 : Int) * 1099511627776 < ((1447946175443 : Int)+1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43086418405481639036135823230956307381947039317521578093658693253802937328276295072038636532207061476396304860076976184711007843629388545872790719190532095 rfl
  have hBridge14 : (rdn q11EdgeS004G012082F00AtanPositive.lo) = N3.frac (1447946175443) 1099511627776 := root129_rdn_cert (1447946175443 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1447946175445 : Int)-1) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) < (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1320659757340037658152107486114774245948267947123279996494119472908820340932170168639929933804011303837253452581067878738217371912095416389287642390331391 rfl
  have hInt17 : (58479653028933876607948359003498955937857534579496052233913217852867981505931027225229733030889770014523158521129216017156116907448158010212855325713816717 : Int) * 1099511627776 ≤ (1447946175445 : Int) * ((477313995361328125 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43086418063698933132855774087120854348289708252095798271436281490214954524882729809968300154359888178970564182176771727674632739797088583610712357609668608 rfl
  have hBridge18 : (rup q11EdgeS004G012082F00AtanPositive.hi) = N3.frac (1447946175445) 1099511627776 := root129_rup_cert (1447946175445 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082F00AtanValue.lo = N3.frac (1447946175443) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G012082F00AtanValue.hi = N3.frac (1447946175445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1447946175443 : Int) * 1099511627776 = (1447946175443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082F00AtanPositive.lo) = q11EdgeS004G012082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1447946175445 : Int) * 1099511627776 = (1447946175445 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082F00AtanPositive.hi) = q11EdgeS004G012082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082F00 : EV := ⟨⟨((1016740569475 : Rat) / 1099511627776), ((127092571185 : Rat) / 137438953472)⟩, ⟨((34607124111 : Rat) / 34359738368), ((1107427971553 : Rat) / 1099511627776)⟩, ⟨((1447946175443 : Rat) / 1099511627776), ((1447946175445 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G012082F00AtU_exact : edge q11EdgeS004G012082F00U q11EdgeS004G012082Y = q11EdgeS004G012082F00 := by
  refine q11Edge082_exact q11EdgeS004G012082F00U q11EdgeS004G012082Y q11EdgeS004G012082F00LogArgument q11EdgeS004G012082F00AtanArgument q11EdgeS004G012082F00LogValue q11EdgeS004G012082F00AtanValue q11EdgeS004G012082F00
    q11EdgeS004G012082F00LogArgument_exact q11EdgeS004G012082F00AtanArgument_exact q11EdgeS004G012082F00LogValue_exact q11EdgeS004G012082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F00U = N3.frac (14726833039907302131621) (5556984104937970645000) := rfl
  have hBridge5 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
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
  have hInt17 : 0 < (5556984104937970645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5556984104937970644999 rfl
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (14726833039907302131621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14726833039907302131621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082F00LogValue.lo = N3.frac (34607124111) (17179869184) := rfl
  have hBridge25 : q11EdgeS004G012082F00LogValue.hi = N3.frac (1107427971553) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (34607124111 : Int) * (34359738368 : Int) = (34607124111 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.lo) = N3.frac (34607124111) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1107427971553 : Int) * (1099511627776 : Int) = (1107427971553 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.hi) = N3.frac (1107427971553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082F00AtanValue.lo = N3.frac (1447946175443) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G012082F00AtanValue.hi = N3.frac (1447946175445) (1099511627776) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((34607124111 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (247385743 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.lo) - (1 : Rat)) = N3.frac (247385743) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (188486199369006247019806720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14726833039907302131621 : Int) * (247385743 : Int) * (188486199369006247019806720000 : Int) = (3596454623508802160865296031 : Int) * 5556984104937970645000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS004G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.lo) - (1 : Rat))) = N3.frac (3596454623508802160865296031) (188486199369006247019806720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (1447946175443 : Int) * (9546825998040166411553210368 : Int) = (8645982047417354616678203125 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082F00AtanValue.lo) = N3.frac (8645982047417354616678203125) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (188486199369006247019806720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (190936519960803328231064207360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3596454623508802160865296031 : Int) * 9546825998040166411553210368 + (8645982047417354616678203125 : Int) * 188486199369006247019806720000) * (190936519960803328231064207360000 : Int) = (176562849481961508922520607379403 : Int) * 188486199369006247019806720000 * 9546825998040166411553210368 := rfl
  have hBridge57 : ((q11EdgeS004G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F00AtanValue.lo)) = N3.frac (176562849481961508922520607379403) (190936519960803328231064207360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1107427971553 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (7916343777 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.hi) - (1 : Rat)) = N3.frac (7916343777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (359409919926218029611414978560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14726833039907302131621 : Int) * (7916343777 : Int) * (359409919926218029611414978560000 : Int) = (6857804299434597875677455192501 : Int) * 5556984104937970645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.hi) - (1 : Rat))) = N3.frac (6857804299434597875677455192501) (359409919926218029611414978560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (1447946175445 : Int) * (9546825998040166411553210368 : Int) = (8645982047429297024751171875 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082F00AtanValue.hi) = N3.frac (8645982047429297024751171875) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (359409919926218029611414978560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((6857804299434597875677455192501 : Int) * 9546825998040166411553210368 + (8645982047429297024751171875 : Int) * 359409919926218029611414978560000) * (6109968638745706503394054635520000 : Int) = (5650011183445138259727266738272517 : Int) * 359409919926218029611414978560000 * 9546825998040166411553210368 := rfl
  have hBridge77 : ((q11EdgeS004G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F00AtanValue.hi)) = N3.frac (5650011183445138259727266738272517) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (190936519960803328231064207360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1016740569475 : Int) * 190936519960803328231064207360000 ≤ (176562849481961508922520607379403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158496400650214308135703809097728 rfl
  have hInt80 : (176562849481961508922520607379403 : Int) * 1099511627776 < ((1016740569475 : Int)+1) * 190936519960803328231064207360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32440119310589020095360398262271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F00AtanValue.lo))) = N3.frac (1016740569475) 1099511627776 := root129_rdn_cert (1016740569475 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6109968638745706503394054635520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1016740569480 : Int)-1) * 6109968638745706503394054635520000 < (5650011183445138259727266738272517 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5228057019037960747912743660552191 rfl
  have hInt84 : (5650011183445138259727266738272517 : Int) * 1099511627776 ≤ (1016740569480 : Int) * 6109968638745706503394054635520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 881911619707745755481310974967808 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F00AtanValue.hi))) = N3.frac (1016740569480) 1099511627776 := root129_rup_cert (1016740569480 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082F00.g.lo = N3.frac (1016740569475) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1016740569475 : Int) * 1099511627776 = (1016740569475 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F00AtanValue.lo))) = q11EdgeS004G012082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082F00.g.hi = N3.frac (127092571185) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1016740569480 : Int) * 137438953472 = (127092571185 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F00AtanValue.hi))) = q11EdgeS004G012082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082F00.l.lo = N3.frac (34607124111) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (34607124111 : Int) * 34359738368 = (34607124111 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.lo) = q11EdgeS004G012082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082F00.l.hi = N3.frac (1107427971553) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1107427971553 : Int) * 1099511627776 = (1107427971553 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F00LogValue.hi) = q11EdgeS004G012082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082F00.a.lo = N3.frac (1447946175443) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1447946175443 : Int) * 1099511627776 = (1447946175443 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G012082F00AtanValue.lo = q11EdgeS004G012082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082F00.a.hi = N3.frac (1447946175445) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1447946175445 : Int) * 1099511627776 = (1447946175445 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G012082F00AtanValue.hi = q11EdgeS004G012082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082F00_exact : edge (q11EdgeS004G012082X + frequencyEdge 0) q11EdgeS004G012082Y = q11EdgeS004G012082F00 := by
  rw [q11EdgeS004G012082F00U_exact]
  exact q11EdgeS004G012082F00AtU_exact

end Li2Lean.P0.Q11Data
end
