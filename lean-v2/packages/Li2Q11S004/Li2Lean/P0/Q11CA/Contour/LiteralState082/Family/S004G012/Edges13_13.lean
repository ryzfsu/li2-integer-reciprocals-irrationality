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
def q11EdgeS004G012082F04U : Rat := ((36954769459659184711621 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082F04LogArgument : Rat := ((1380259387540085250076359930850112860932447641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082F04AtanArgument : Rat := ((36954769459659184711621 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082F04U_exact : q11EdgeS004G012082X + frequencyEdge 4 = q11EdgeS004G012082F04U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 2 + (9 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (36954769459659184711621 : Int) * 5556984104937970645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G012082X + frequencyEdge 4) = N3.frac (36954769459659184711621) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082F04U = N3.frac (36954769459659184711621) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36954769459659184711621 : Int) * 5556984104937970645000 = (36954769459659184711621 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X + frequencyEdge 4) = q11EdgeS004G012082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082F04LogArgument_exact : q11EdgeS004G012082F04U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082F04LogArgument := by
  have hBridge1 : q11EdgeS004G012082F04U = N3.frac (36954769459659184711621) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36954769459659184711621 : Int) * (36954769459659184711621 : Int) * (30880072342533258745447043090881716025000000 : Int) = (1365654985816559190779137430850112860932447641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082F04U * q11EdgeS004G012082F04U) = N3.frac (1365654985816559190779137430850112860932447641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04U ^ 2) = (q11EdgeS004G012082F04U * q11EdgeS004G012082F04U) := pow_two q11EdgeS004G012082F04U
  have hBridge8 : (q11EdgeS004G012082F04U ^ 2) = N3.frac (1365654985816559190779137430850112860932447641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1365654985816559190779137430850112860932447641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (1380259387540085250076359930850112860932447641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082F04U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (1380259387540085250076359930850112860932447641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082F04LogArgument = N3.frac (1380259387540085250076359930850112860932447641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1380259387540085250076359930850112860932447641 : Int) * 30880072342533258745447043090881716025000000 = (1380259387540085250076359930850112860932447641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082F04U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082F04AtanArgument_exact : q11EdgeS004G012082F04U / q11EdgeS004G012082Y = q11EdgeS004G012082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G012082F04U = N3.frac (36954769459659184711621) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (36954769459659184711621 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (36954769459659184711621 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082F04U / q11EdgeS004G012082Y) = N3.frac (36954769459659184711621) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082F04AtanArgument = N3.frac (36954769459659184711621) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (36954769459659184711621 : Int) * 3821570583350000000000 = (36954769459659184711621 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082F04U / q11EdgeS004G012082Y) = q11EdgeS004G012082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082F04LogK : Int := 6
def q11EdgeS004G012082F04LogDown : Rat := ((767895730777 : Rat) / 1099511627776)
def q11EdgeS004G012082F04LogUp : Rat := ((383947865389 : Rat) / 549755813888)
def q11EdgeS004G012082F04LogY : Rat := ((-331615896999 : Rat) / 1867407358553)
theorem q11EdgeS004G012082F04LogK_exact : logRed q11EdgeS004G012082F04LogArgument = q11EdgeS004G012082F04LogK := by
  have hBridge1 : q11EdgeS004G012082F04LogArgument = N3.frac (1380259387540085250076359930850112860932447641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5487305980176403434739015620074089223862039 : Int) * 1380259387540085250076359930850112860932447641 + (245268388863560592558389239236781590848557087 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082F04LogArgument.num = (1380259387540085250076359930850112860932447641 : Int) ∧ q11EdgeS004G012082F04LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (-5487305980176403434739015620074089223862039) (245268388863560592558389239236781590848557087) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1380259387540085250076359930850112860932447641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1380259387540085250076359930850112860932447641 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1380259387540085250076359930850112860932447641 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (988162314961064279854305378908214912800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1380259387540085250076359930850112860932447641 : Int) * 1 * (988162314961064279854305378908214912800000000 : Int) = (1380259387540085250076359930850112860932447641 : Int) * 30880072342533258745447043090881716025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082F04LogArgument / pow2z (5 : Int)) = N3.frac (1380259387540085250076359930850112860932447641) (988162314961064279854305378908214912800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (988162314961064279854305378908214912800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 988162314961064279854305378908214912799999999 rfl
  have hInt41 : (4 : Int) * 988162314961064279854305378908214912800000000 < (1380259387540085250076359930850112860932447641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188128902775998630811858276917478931597342922 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G012082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G012082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1380259387540085250076359930850112860932447641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G012082F04LogArgument (5) he hBridge42
theorem q11EdgeS004G012082F04LogDown_exact : rdn (q11EdgeS004G012082F04LogArgument / pow2z q11EdgeS004G012082F04LogK) = q11EdgeS004G012082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogArgument = N3.frac (1380259387540085250076359930850112860932447641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1976324629922128559708610757816429825600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1380259387540085250076359930850112860932447641 : Int) * 1 * (1976324629922128559708610757816429825600000000 : Int) = (1380259387540085250076359930850112860932447641 : Int) * 30880072342533258745447043090881716025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F04LogArgument / pow2z q11EdgeS004G012082F04LogK) = N3.frac (1380259387540085250076359930850112860932447641) (1976324629922128559708610757816429825600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1976324629922128559708610757816429825600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (767895730777 : Int) * 1976324629922128559708610757816429825600000000 ≤ (1380259387540085250076359930850112860932447641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 666954800480399812979245450897160440601276416 rfl
  have hInt18 : (1380259387540085250076359930850112860932447641 : Int) * 1099511627776 < ((767895730777 : Int)+1) * 1976324629922128559708610757816429825600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1309369829441728746729365306919269384998723583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082F04LogArgument / pow2z q11EdgeS004G012082F04LogK)) = N3.frac (767895730777) 1099511627776 := root129_rdn_cert (767895730777 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F04LogDown = N3.frac (767895730777) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (767895730777 : Int) * 1099511627776 = (767895730777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082F04LogArgument / pow2z q11EdgeS004G012082F04LogK)) = q11EdgeS004G012082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F04LogUp_exact : rup (q11EdgeS004G012082F04LogArgument / pow2z q11EdgeS004G012082F04LogK) = q11EdgeS004G012082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G012082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G012082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogArgument = N3.frac (1380259387540085250076359930850112860932447641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1976324629922128559708610757816429825600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1380259387540085250076359930850112860932447641 : Int) * 1 * (1976324629922128559708610757816429825600000000 : Int) = (1380259387540085250076359930850112860932447641 : Int) * 30880072342533258745447043090881716025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F04LogArgument / pow2z q11EdgeS004G012082F04LogK) = N3.frac (1380259387540085250076359930850112860932447641) (1976324629922128559708610757816429825600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1976324629922128559708610757816429825600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((767895730778 : Int)-1) * 1976324629922128559708610757816429825600000000 < (1380259387540085250076359930850112860932447641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 666954800480399812979245450897160440601276415 rfl
  have hInt18 : (1380259387540085250076359930850112860932447641 : Int) * 1099511627776 ≤ (767895730778 : Int) * 1976324629922128559708610757816429825600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1309369829441728746729365306919269384998723584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082F04LogArgument / pow2z q11EdgeS004G012082F04LogK)) = N3.frac (767895730778) 1099511627776 := root129_rup_cert (767895730778 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082F04LogUp = N3.frac (383947865389) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (767895730778 : Int) * 549755813888 = (383947865389 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082F04LogArgument / pow2z q11EdgeS004G012082F04LogK)) = q11EdgeS004G012082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082F04LogY_exact : logCoordinate q11EdgeS004G012082F04LogDown = q11EdgeS004G012082F04LogY := by
  have hBridge1 : q11EdgeS004G012082F04LogDown = N3.frac (767895730777) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((767895730777 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-331615896999 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082F04LogDown - (1 : Rat)) = N3.frac (-331615896999) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((767895730777 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1867407358553 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082F04LogDown + (1 : Rat)) = N3.frac (1867407358553) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-331615896999 : Int) * 1099511627776 * (1867407358553 : Int) = (-331615896999 : Int) * 1099511627776 * (1867407358553 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082F04LogDown - (1 : Rat)) / (q11EdgeS004G012082F04LogDown + (1 : Rat))) = N3.frac (-331615896999) (1867407358553) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082F04LogDown = ((q11EdgeS004G012082F04LogDown - (1 : Rat)) / (q11EdgeS004G012082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082F04LogDown = N3.frac (-331615896999) (1867407358553) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt23 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-331615896999 : Int) * 1867407358553 = (-331615896999 : Int) * 1867407358553 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082F04LogDown = q11EdgeS004G012082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082F04LogH0 : Rat := ((200668941795202033826171518149363500551607241787732014198506311703636187748455616440641150600579610235938630740988335347214668 : Rat) / 198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865)
def q11EdgeS004G012082F04LogH1 : Rat := ((58036331342910546535012970207571004087635576174645776453652440840775258211651799288571271859185293409 : Rat) / 170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955)
def q11EdgeS004G012082F04LogH2 : Rat := ((3340717005339477196962297817925060077339384055525614374368660692065905971808 : Rat) / 16326576380656451153941027122213180072518278601350501413247818514327178339665)
def q11EdgeS004G012082F04LogH3 : Rat := ((137132570974073232549346780320278535704774299410775 : Rat) / 936368916354798800839981054488933263908455635653037)
def q11EdgeS004G012082F04LogH4 : Rat := ((39349034598838882119645908 : Rat) / 345233814035011377523127091)
def q11EdgeS004G012082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F04LogP1 : Rat := ((109969103142451377206001 : Rat) / 3487210242777892702253809)
def q11EdgeS004G012082F04LogP2 : Rat := ((12093203645955109365209547242092381269190412001 : Rat) / 12160635277335049361558195512843289141668255008481)
def q11EdgeS004G012082F04LogP3 : Rat := ((1329878759064706469357931170779117393832015158373859601574269439618001 : Rat) / 42406691897808964036210460057696571616930593769741562112331996141109554129)
def q11EdgeS004G012082F04LogP4 : Rat := ((146245574422541950139363699693253549474315054356467107275078133844203733849606675268124824001 : Rat) / 147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361)
def q11EdgeS004G012082F04LogP5 : Rat := ((16082494657799564723470366260264233183034055300240660106212080432789204875162478987505766564511891201734081246030001 : Rat) / 515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049)
def q11EdgeS004G012082F04LogP6 : Rat := ((1768577513811483599342180991583068291189689200572847591359656102381433982430217759949374580418872384748742611772260281834374896524803236001 : Rat) / 1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641)
theorem q11EdgeS004G012082F04LogH6_exact : hsum (q11EdgeS004G012082F04LogY ^ 2) 6 0 = q11EdgeS004G012082F04LogH6 := by
  have hBridge1 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt2 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge6 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge8 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082F04LogH5_exact : hsum (q11EdgeS004G012082F04LogY ^ 2) 5 1 = q11EdgeS004G012082F04LogH5 := by
  have hBridge1 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt2 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge6 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge8 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109969103142451377206001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3487210242777892702253809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH6)) = q11EdgeS004G012082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 5 0 q11EdgeS004G012082F04LogH6 q11EdgeS004G012082F04LogH5 q11EdgeS004G012082F04LogH6_exact hBridge32
theorem q11EdgeS004G012082F04LogH4_exact : hsum (q11EdgeS004G012082F04LogY ^ 2) 4 2 = q11EdgeS004G012082F04LogH4 := by
  have hBridge1 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt2 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge6 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge8 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogH4 = N3.frac (39349034598838882119645908) (345233814035011377523127091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38359312670556819724791899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109969103142451377206001 : Int) * (1 : Int) * (38359312670556819724791899 : Int) = (109969103142451377206001 : Int) * 3487210242777892702253809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH5) = N3.frac (109969103142451377206001) (38359312670556819724791899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38359312670556819724791899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (345233814035011377523127091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38359312670556819724791899 + (109969103142451377206001 : Int) * 9) * (345233814035011377523127091 : Int) = (39349034598838882119645908 : Int) * 9 * 38359312670556819724791899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH5)) = N3.frac (39349034598838882119645908) (345233814035011377523127091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (345233814035011377523127091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (345233814035011377523127091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39349034598838882119645908 : Int) * 345233814035011377523127091 = (39349034598838882119645908 : Int) * 345233814035011377523127091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH5)) = q11EdgeS004G012082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 4 1 q11EdgeS004G012082F04LogH5 q11EdgeS004G012082F04LogH4 q11EdgeS004G012082F04LogH5_exact hBridge32
theorem q11EdgeS004G012082F04LogH3_exact : hsum (q11EdgeS004G012082F04LogY ^ 2) 3 3 = q11EdgeS004G012082F04LogH3 := by
  have hBridge1 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt2 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge6 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge8 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogH3 = N3.frac (137132570974073232549346780320278535704774299410775) (936368916354798800839981054488933263908455635653037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F04LogH4 = N3.frac (39349034598838882119645908) (345233814035011377523127091) := rfl
  have hInt19 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (345233814035011377523127091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (133766988050685542977140150641276180558350805093291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109969103142451377206001 : Int) * (39349034598838882119645908 : Int) * (133766988050685542977140150641276180558350805093291 : Int) = (480797560483955653172375668428907878060499188212 : Int) * 3487210242777892702253809 * 345233814035011377523127091 := rfl
  have hBridge23 : ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH4) = N3.frac (480797560483955653172375668428907878060499188212) (133766988050685542977140150641276180558350805093291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133766988050685542977140150641276180558350805093291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (936368916354798800839981054488933263908455635653037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 133766988050685542977140150641276180558350805093291 + (480797560483955653172375668428907878060499188212 : Int) * 7) * (936368916354798800839981054488933263908455635653037 : Int) = (137132570974073232549346780320278535704774299410775 : Int) * 7 * 133766988050685542977140150641276180558350805093291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH4)) = N3.frac (137132570974073232549346780320278535704774299410775) (936368916354798800839981054488933263908455635653037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (936368916354798800839981054488933263908455635653037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (936368916354798800839981054488933263908455635653037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137132570974073232549346780320278535704774299410775 : Int) * 936368916354798800839981054488933263908455635653037 = (137132570974073232549346780320278535704774299410775 : Int) * 936368916354798800839981054488933263908455635653037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH4)) = q11EdgeS004G012082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 3 2 q11EdgeS004G012082F04LogH4 q11EdgeS004G012082F04LogH3 q11EdgeS004G012082F04LogH4_exact hBridge32
theorem q11EdgeS004G012082F04LogH2_exact : hsum (q11EdgeS004G012082F04LogY ^ 2) 2 4 = q11EdgeS004G012082F04LogH2 := by
  have hBridge1 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt2 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge6 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge8 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogH2 = N3.frac (3340717005339477196962297817925060077339384055525614374368660692065905971808) (16326576380656451153941027122213180072518278601350501413247818514327178339665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F04LogH3 = N3.frac (137132570974073232549346780320278535704774299410775) (936368916354798800839981054488933263908455635653037) := rfl
  have hInt19 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (936368916354798800839981054488933263908455635653037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3265315276131290230788205424442636014503655720270100282649563702865435667933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109969103142451377206001 : Int) * (137132570974073232549346780320278535704774299410775 : Int) * (3265315276131290230788205424442636014503655720270100282649563702865435667933 : Int) = (15080345841637393234818478696484812567145667051102818343819397840094060775 : Int) * 3487210242777892702253809 * 936368916354798800839981054488933263908455635653037 := rfl
  have hBridge23 : ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH3) = N3.frac (15080345841637393234818478696484812567145667051102818343819397840094060775) (3265315276131290230788205424442636014503655720270100282649563702865435667933) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3265315276131290230788205424442636014503655720270100282649563702865435667933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16326576380656451153941027122213180072518278601350501413247818514327178339665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3265315276131290230788205424442636014503655720270100282649563702865435667933 + (15080345841637393234818478696484812567145667051102818343819397840094060775 : Int) * 5) * (16326576380656451153941027122213180072518278601350501413247818514327178339665 : Int) = (3340717005339477196962297817925060077339384055525614374368660692065905971808 : Int) * 5 * 3265315276131290230788205424442636014503655720270100282649563702865435667933 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH3)) = N3.frac (3340717005339477196962297817925060077339384055525614374368660692065905971808) (16326576380656451153941027122213180072518278601350501413247818514327178339665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16326576380656451153941027122213180072518278601350501413247818514327178339665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16326576380656451153941027122213180072518278601350501413247818514327178339665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3340717005339477196962297817925060077339384055525614374368660692065905971808 : Int) * 16326576380656451153941027122213180072518278601350501413247818514327178339665 = (3340717005339477196962297817925060077339384055525614374368660692065905971808 : Int) * 16326576380656451153941027122213180072518278601350501413247818514327178339665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH3)) = q11EdgeS004G012082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 2 3 q11EdgeS004G012082F04LogH3 q11EdgeS004G012082F04LogH2 q11EdgeS004G012082F04LogH3_exact hBridge32
theorem q11EdgeS004G012082F04LogH1_exact : hsum (q11EdgeS004G012082F04LogY ^ 2) 1 5 = q11EdgeS004G012082F04LogH1 := by
  have hBridge1 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt2 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge6 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge8 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogH1 = N3.frac (58036331342910546535012970207571004087635576174645776453652440840775258211651799288571271859185293409) (170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F04LogH2 = N3.frac (3340717005339477196962297817925060077339384055525614374368660692065905971808) (16326576380656451153941027122213180072518278601350501413247818514327178339665) := rfl
  have hInt19 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16326576380656451153941027122213180072518278601350501413247818514327178339665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56934204384120791766697927791049824003960356890324508266732381374255293597950952888910747432042033985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109969103142451377206001 : Int) * (3340717005339477196962297817925060077339384055525614374368660692065905971808 : Int) * (56934204384120791766697927791049824003960356890324508266732381374255293597950952888910747432042033985 : Int) = (367375652929918256105014138840393361225073094773756062306686488839988204566948799886841475714419808 : Int) * 3487210242777892702253809 * 16326576380656451153941027122213180072518278601350501413247818514327178339665 := rfl
  have hBridge23 : ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH2) = N3.frac (367375652929918256105014138840393361225073094773756062306686488839988204566948799886841475714419808) (56934204384120791766697927791049824003960356890324508266732381374255293597950952888910747432042033985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56934204384120791766697927791049824003960356890324508266732381374255293597950952888910747432042033985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56934204384120791766697927791049824003960356890324508266732381374255293597950952888910747432042033985 + (367375652929918256105014138840393361225073094773756062306686488839988204566948799886841475714419808 : Int) * 3) * (170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955 : Int) = (58036331342910546535012970207571004087635576174645776453652440840775258211651799288571271859185293409 : Int) * 3 * 56934204384120791766697927791049824003960356890324508266732381374255293597950952888910747432042033985 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH2)) = N3.frac (58036331342910546535012970207571004087635576174645776453652440840775258211651799288571271859185293409) (170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58036331342910546535012970207571004087635576174645776453652440840775258211651799288571271859185293409 : Int) * 170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955 = (58036331342910546535012970207571004087635576174645776453652440840775258211651799288571271859185293409 : Int) * 170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH2)) = q11EdgeS004G012082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 1 4 q11EdgeS004G012082F04LogH2 q11EdgeS004G012082F04LogH1 q11EdgeS004G012082F04LogH2_exact hBridge32
theorem q11EdgeS004G012082F04LogH0_exact : hsum (q11EdgeS004G012082F04LogY ^ 2) 0 6 = q11EdgeS004G012082F04LogH0 := by
  have hBridge1 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt2 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge6 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge8 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082F04LogH0 = N3.frac (200668941795202033826171518149363500551607241787732014198506311703636187748455616440641150600579610235938630740988335347214668) (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082F04LogH1 = N3.frac (58036331342910546535012970207571004087635576174645776453652440840775258211651799288571271859185293409) (170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955) := rfl
  have hInt19 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (109969103142451377206001 : Int) * (58036331342910546535012970207571004087635576174645776453652440840775258211651799288571271859185293409 : Int) * (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 : Int) = (2127401102486004513158847753932799648004763312033372764223459887876930814179020753840373712655609790402269281841701273515803 : Int) * 3487210242777892702253809 * 170802613152362375300093783373149472011881070670973524800197144122765880793852858666732242296126101955 := rfl
  have hBridge23 : ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH1) = N3.frac (2127401102486004513158847753932799648004763312033372764223459887876930814179020753840373712655609790402269281841701273515803) (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 + (2127401102486004513158847753932799648004763312033372764223459887876930814179020753840373712655609790402269281841701273515803 : Int) * 1) * (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 : Int) = (200668941795202033826171518149363500551607241787732014198506311703636187748455616440641150600579610235938630740988335347214668 : Int) * 1 * 198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH1)) = N3.frac (200668941795202033826171518149363500551607241787732014198506311703636187748455616440641150600579610235938630740988335347214668) (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200668941795202033826171518149363500551607241787732014198506311703636187748455616440641150600579610235938630740988335347214668 : Int) * 198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 = (200668941795202033826171518149363500551607241787732014198506311703636187748455616440641150600579610235938630740988335347214668 : Int) * 198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082F04LogY ^ 2) * q11EdgeS004G012082F04LogH1)) = q11EdgeS004G012082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 0 5 q11EdgeS004G012082F04LogH1 q11EdgeS004G012082F04LogH0 q11EdgeS004G012082F04LogH1_exact hBridge32
theorem q11EdgeS004G012082F04LogP0_exact : (q11EdgeS004G012082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F04LogP0 := by
  have hBridge1 : q11EdgeS004G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082F04LogP1_exact : (q11EdgeS004G012082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F04LogP1 := by
  have hBridge1 : q11EdgeS004G012082F04LogP1 = N3.frac (109969103142451377206001) (3487210242777892702253809) := rfl
  have hBridge2 : q11EdgeS004G012082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt4 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge8 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge10 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (109969103142451377206001 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1 * 3487210242777892702253809 := rfl
  have hBridge15 : (q11EdgeS004G012082F04LogP0 * (q11EdgeS004G012082F04LogY ^ 2)) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (109969103142451377206001 : Int) * 3487210242777892702253809 = (109969103142451377206001 : Int) * 3487210242777892702253809 := rfl
  have hBridge19 : (q11EdgeS004G012082F04LogP0 * (q11EdgeS004G012082F04LogY ^ 2)) = q11EdgeS004G012082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 0 q11EdgeS004G012082F04LogP0 q11EdgeS004G012082F04LogP1 q11EdgeS004G012082F04LogP0_exact hBridge19
theorem q11EdgeS004G012082F04LogP2_exact : (q11EdgeS004G012082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F04LogP2 := by
  have hBridge1 : q11EdgeS004G012082F04LogP2 = N3.frac (12093203645955109365209547242092381269190412001) (12160635277335049361558195512843289141668255008481) := rfl
  have hBridge2 : q11EdgeS004G012082F04LogP1 = N3.frac (109969103142451377206001) (3487210242777892702253809) := rfl
  have hBridge3 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt4 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge8 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge10 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge9.trans hBridge8
  have hInt11 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12160635277335049361558195512843289141668255008481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (109969103142451377206001 : Int) * (109969103142451377206001 : Int) * (12160635277335049361558195512843289141668255008481 : Int) = (12093203645955109365209547242092381269190412001 : Int) * 3487210242777892702253809 * 3487210242777892702253809 := rfl
  have hBridge15 : (q11EdgeS004G012082F04LogP1 * (q11EdgeS004G012082F04LogY ^ 2)) = N3.frac (12093203645955109365209547242092381269190412001) (12160635277335049361558195512843289141668255008481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12160635277335049361558195512843289141668255008481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12160635277335049361558195512843289141668255008481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12093203645955109365209547242092381269190412001 : Int) * 12160635277335049361558195512843289141668255008481 = (12093203645955109365209547242092381269190412001 : Int) * 12160635277335049361558195512843289141668255008481 := rfl
  have hBridge19 : (q11EdgeS004G012082F04LogP1 * (q11EdgeS004G012082F04LogY ^ 2)) = q11EdgeS004G012082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 1 q11EdgeS004G012082F04LogP1 q11EdgeS004G012082F04LogP2 q11EdgeS004G012082F04LogP1_exact hBridge19
theorem q11EdgeS004G012082F04LogP3_exact : (q11EdgeS004G012082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F04LogP3 := by
  have hBridge1 : q11EdgeS004G012082F04LogP3 = N3.frac (1329878759064706469357931170779117393832015158373859601574269439618001) (42406691897808964036210460057696571616930593769741562112331996141109554129) := rfl
  have hBridge2 : q11EdgeS004G012082F04LogP2 = N3.frac (12093203645955109365209547242092381269190412001) (12160635277335049361558195512843289141668255008481) := rfl
  have hBridge3 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt4 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge8 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge10 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge9.trans hBridge8
  have hInt11 : (12160635277335049361558195512843289141668255008481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42406691897808964036210460057696571616930593769741562112331996141109554129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12093203645955109365209547242092381269190412001 : Int) * (109969103142451377206001 : Int) * (42406691897808964036210460057696571616930593769741562112331996141109554129 : Int) = (1329878759064706469357931170779117393832015158373859601574269439618001 : Int) * 12160635277335049361558195512843289141668255008481 * 3487210242777892702253809 := rfl
  have hBridge15 : (q11EdgeS004G012082F04LogP2 * (q11EdgeS004G012082F04LogY ^ 2)) = N3.frac (1329878759064706469357931170779117393832015158373859601574269439618001) (42406691897808964036210460057696571616930593769741562112331996141109554129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42406691897808964036210460057696571616930593769741562112331996141109554129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42406691897808964036210460057696571616930593769741562112331996141109554129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1329878759064706469357931170779117393832015158373859601574269439618001 : Int) * 42406691897808964036210460057696571616930593769741562112331996141109554129 = (1329878759064706469357931170779117393832015158373859601574269439618001 : Int) * 42406691897808964036210460057696571616930593769741562112331996141109554129 := rfl
  have hBridge19 : (q11EdgeS004G012082F04LogP2 * (q11EdgeS004G012082F04LogY ^ 2)) = q11EdgeS004G012082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 2 q11EdgeS004G012082F04LogP2 q11EdgeS004G012082F04LogP3 q11EdgeS004G012082F04LogP2_exact hBridge19
theorem q11EdgeS004G012082F04LogP4_exact : (q11EdgeS004G012082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F04LogP4 := by
  have hBridge1 : q11EdgeS004G012082F04LogP4 = N3.frac (146245574422541950139363699693253549474315054356467107275078133844203733849606675268124824001) (147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361) := rfl
  have hBridge2 : q11EdgeS004G012082F04LogP3 = N3.frac (1329878759064706469357931170779117393832015158373859601574269439618001) (42406691897808964036210460057696571616930593769741562112331996141109554129) := rfl
  have hBridge3 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt4 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge8 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge10 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge9.trans hBridge8
  have hInt11 : (42406691897808964036210460057696571616930593769741562112331996141109554129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1329878759064706469357931170779117393832015158373859601574269439618001 : Int) * (109969103142451377206001 : Int) * (147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361 : Int) = (146245574422541950139363699693253549474315054356467107275078133844203733849606675268124824001 : Int) * 42406691897808964036210460057696571616930593769741562112331996141109554129 * 3487210242777892702253809 := rfl
  have hBridge15 : (q11EdgeS004G012082F04LogP3 * (q11EdgeS004G012082F04LogY ^ 2)) = N3.frac (146245574422541950139363699693253549474315054356467107275078133844203733849606675268124824001) (147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146245574422541950139363699693253549474315054356467107275078133844203733849606675268124824001 : Int) * 147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361 = (146245574422541950139363699693253549474315054356467107275078133844203733849606675268124824001 : Int) * 147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361 := rfl
  have hBridge19 : (q11EdgeS004G012082F04LogP3 * (q11EdgeS004G012082F04LogY ^ 2)) = q11EdgeS004G012082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 3 q11EdgeS004G012082F04LogP3 q11EdgeS004G012082F04LogP4 q11EdgeS004G012082F04LogP3_exact hBridge19
theorem q11EdgeS004G012082F04LogP5_exact : (q11EdgeS004G012082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F04LogP5 := by
  have hBridge1 : q11EdgeS004G012082F04LogP5 = N3.frac (16082494657799564723470366260264233183034055300240660106212080432789204875162478987505766564511891201734081246030001) (515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049) := rfl
  have hBridge2 : q11EdgeS004G012082F04LogP4 = N3.frac (146245574422541950139363699693253549474315054356467107275078133844203733849606675268124824001) (147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361) := rfl
  have hBridge3 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt4 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge8 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge10 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge9.trans hBridge8
  have hInt11 : (147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146245574422541950139363699693253549474315054356467107275078133844203733849606675268124824001 : Int) * (109969103142451377206001 : Int) * (515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049 : Int) = (16082494657799564723470366260264233183034055300240660106212080432789204875162478987505766564511891201734081246030001 : Int) * 147881050348365692900514098158570971438858069844998722770733458114948814540132345166001941381927361 * 3487210242777892702253809 := rfl
  have hBridge15 : (q11EdgeS004G012082F04LogP4 * (q11EdgeS004G012082F04LogY ^ 2)) = N3.frac (16082494657799564723470366260264233183034055300240660106212080432789204875162478987505766564511891201734081246030001) (515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16082494657799564723470366260264233183034055300240660106212080432789204875162478987505766564511891201734081246030001 : Int) * 515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049 = (16082494657799564723470366260264233183034055300240660106212080432789204875162478987505766564511891201734081246030001 : Int) * 515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049 := rfl
  have hBridge19 : (q11EdgeS004G012082F04LogP4 * (q11EdgeS004G012082F04LogY ^ 2)) = q11EdgeS004G012082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 4 q11EdgeS004G012082F04LogP4 q11EdgeS004G012082F04LogP5 q11EdgeS004G012082F04LogP4_exact hBridge19
theorem q11EdgeS004G012082F04LogP6_exact : (q11EdgeS004G012082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F04LogP6 := by
  have hBridge1 : q11EdgeS004G012082F04LogP6 = N3.frac (1768577513811483599342180991583068291189689200572847591359656102381433982430217759949374580418872384748742611772260281834374896524803236001) (1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641) := rfl
  have hBridge2 : q11EdgeS004G012082F04LogP5 = N3.frac (16082494657799564723470366260264233183034055300240660106212080432789204875162478987505766564511891201734081246030001) (515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049) := rfl
  have hBridge3 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hInt4 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge8 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge10 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge9.trans hBridge8
  have hInt11 : (515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16082494657799564723470366260264233183034055300240660106212080432789204875162478987505766564511891201734081246030001 : Int) * (109969103142451377206001 : Int) * (1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641 : Int) = (1768577513811483599342180991583068291189689200572847591359656102381433982430217759949374580418872384748742611772260281834374896524803236001 : Int) * 515692313487574102111721221806313508840525918118697769959176238482491576452666482303378641267335066092302237556225023568049 * 3487210242777892702253809 := rfl
  have hBridge15 : (q11EdgeS004G012082F04LogP5 * (q11EdgeS004G012082F04LogY ^ 2)) = N3.frac (1768577513811483599342180991583068291189689200572847591359656102381433982430217759949374580418872384748742611772260281834374896524803236001) (1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1768577513811483599342180991583068291189689200572847591359656102381433982430217759949374580418872384748742611772260281834374896524803236001 : Int) * 1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641 = (1768577513811483599342180991583068291189689200572847591359656102381433982430217759949374580418872384748742611772260281834374896524803236001 : Int) * 1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641 := rfl
  have hBridge19 : (q11EdgeS004G012082F04LogP5 * (q11EdgeS004G012082F04LogY ^ 2)) = q11EdgeS004G012082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04LogY ^ 2) 5 q11EdgeS004G012082F04LogP5 q11EdgeS004G012082F04LogP6 q11EdgeS004G012082F04LogP5_exact hBridge19
def q11EdgeS004G012082F04LogPositive : QI := ⟨((4178051446457 : Rat) / 1099511627776), ((4178051447253 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082F04LogPositive_exact : logPos q11EdgeS004G012082F04LogArgument q11EdgeS004G012082F04LogK = q11EdgeS004G012082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082F04LogArgument q11EdgeS004G012082F04LogK q11EdgeS004G012082F04LogDown q11EdgeS004G012082F04LogUp q11EdgeS004G012082F04LogY q11EdgeS004G012082F04LogH0 q11EdgeS004G012082F04LogP6 q11EdgeS004G012082F04LogPositive
    q11EdgeS004G012082F04LogDown_exact q11EdgeS004G012082F04LogUp_exact q11EdgeS004G012082F04LogY_exact q11EdgeS004G012082F04LogH0_exact q11EdgeS004G012082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F04LogDown = N3.frac (767895730777) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082F04LogUp = N3.frac (383947865389) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082F04LogY = N3.frac (-331615896999) (1867407358553) := rfl
  have hBridge7 : q11EdgeS004G012082F04LogH0 = N3.frac (200668941795202033826171518149363500551607241787732014198506311703636187748455616440641150600579610235938630740988335347214668) (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865) := rfl
  have hBridge8 : q11EdgeS004G012082F04LogP6 = N3.frac (1768577513811483599342180991583068291189689200572847591359656102381433982430217759949374580418872384748742611772260281834374896524803236001) (1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (767895730777 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 767895730776 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1867407358553 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1867407358552 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-331615896999 : Int) * 1 < (0 : Int) * 1867407358553 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 331615896998 rfl
  have hBridge16 : q11EdgeS004G012082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082F04LogY) = N3.frac (331615896999) (1867407358553) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-331615896999) (1867407358553))
  have hInt18 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-331615896999 : Int) * (200668941795202033826171518149363500551607241787732014198506311703636187748455616440641150600579610235938630740988335347214668 : Int) * (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 : Int) = (-66545011133256043801695008033126785696331866776583028242266674601564406250160883422902706795082655017700591059888682861962410245029981332 : Int) * 1867407358553 * 198541540692716029313012670395430700903602478475698641434282851815759256934276595686800776887924000445536361459146634073698865 := rfl
  have hBridge22 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0) = N3.frac (-66545011133256043801695008033126785696331866776583028242266674601564406250160883422902706795082655017700591059888682861962410245029981332) (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-66545011133256043801695008033126785696331866776583028242266674601564406250160883422902706795082655017700591059888682861962410245029981332 : Int) * (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 : Int) = (-133090022266512087603390016066253571392663733553166056484533349203128812500321766845805413590165310035401182119777365723924820490059962664 : Int) * 1 * 370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) = N3.frac (-133090022266512087603390016066253571392663733553166056484533349203128812500321766845805413590165310035401182119777365723924820490059962664) (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3358210039670641993768995732040144763667543050548422482357046863650570125150251106849601866267176645945863676433527425946797177054570974960374712123928565076473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (331615896999 : Int) * (1768577513811483599342180991583068291189689200572847591359656102381433982430217759949374580418872384748742611772260281834374896524803236001 : Int) * (3358210039670641993768995732040144763667543050548422482357046863650570125150251106849601866267176645945863676433527425946797177054570974960374712123928565076473 : Int) = (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999 : Int) * 1867407358553 * 1798327517715696435888315485042608630676167913966472454015888908465885759227374899310460758583179924714297488628895567806270755873129234485180948641 := rfl
  have hBridge32 : ((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) = N3.frac (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999) (3358210039670641993768995732040144763667543050548422482357046863650570125150251106849601866267176645945863676433527425946797177054570974960374712123928565076473) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1867407358553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-331615896999 : Int) * (-331615896999 : Int) * (3487210242777892702253809 : Int) = (109969103142451377206001 : Int) * 1867407358553 * 1867407358553 := rfl
  have hBridge37 : (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) = N3.frac (109969103142451377206001) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082F04LogY ^ 2) = (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogY) := pow_two q11EdgeS004G012082F04LogY
  have hBridge39 : (q11EdgeS004G012082F04LogY ^ 2) = N3.frac (109969103142451377206001) (3487210242777892702253809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3487210242777892702253809 - (109969103142451377206001 : Int) * 1) * (3487210242777892702253809 : Int) = (3377241139635441325047808 : Int) * 1 * 3487210242777892702253809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2)) = N3.frac (3377241139635441325047808) (3487210242777892702253809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3358210039670641993768995732040144763667543050548422482357046863650570125150251106849601866267176645945863676433527425946797177054570974960374712123928565076473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3487210242777892702253809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3252308955274774106238657405585878734203564288594298880024444028166908588720788737752572239581918396123232427065300977582551169070643337690714927996309000421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3377241139635441325047808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999 : Int) * 3487210242777892702253809 * (3252308955274774106238657405585878734203564288594298880024444028166908588720788737752572239581918396123232427065300977582551169070643337690714927996309000421376 : Int) = (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999 : Int) * 3358210039670641993768995732040144763667543050548422482357046863650570125150251106849601866267176645945863676433527425946797177054570974960374712123928565076473 * (3377241139635441325047808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))) = N3.frac (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999) (3252308955274774106238657405585878734203564288594298880024444028166908588720788737752572239581918396123232427065300977582551169070643337690714927996309000421376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3252308955274774106238657405585878734203564288594298880024444028166908588720788737752572239581918396123232427065300977582551169070643337690714927996309000421376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999 : Int) * (1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688 : Int) = (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999 : Int) * 1 * 3252308955274774106238657405585878734203564288594298880024444028166908588720788737752572239581918396123232427065300977582551169070643337690714927996309000421376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2)))) = N3.frac (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999) (1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G012082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G012082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G012082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((383947865389 : Int) * 1099511627776 - (767895730777 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G012082F04LogUp - q11EdgeS004G012082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (767895730777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (767895730777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (767895730777 : Int) = (1 : Int) * 1099511627776 * (767895730777 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082F04LogUp - q11EdgeS004G012082F04LogDown) / q11EdgeS004G012082F04LogDown) = N3.frac (1) (767895730777) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12776928038579469703080439807658809312942573990906174171524601539227140884260241469742248084071822270484127392042253840502879592777527398070665788556928215941120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-133090022266512087603390016066253571392663733553166056484533349203128812500321766845805413590165310035401182119777365723924820490059962664 : Int) * 1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688 - (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999 : Int) * 370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345) * (12776928038579469703080439807658809312942573990906174171524601539227140884260241469742248084071822270484127392042253840502879592777527398070665788556928215941120 : Int) = (-4586501009439363538355661762972823403172124340200478383884957442448078253691895761699771140241076469365322736915793664875471867924515844854038954047526480449079 : Int) * 370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 * 1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) = N3.frac (-4586501009439363538355661762972823403172124340200478383884957442448078253691895761699771140241076469365322736915793664875471867924515844854038954047526480449079) (12776928038579469703080439807658809312942573990906174171524601539227140884260241469742248084071822270484127392042253840502879592777527398070665788556928215941120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12776928038579469703080439807658809312942573990906174171524601539227140884260241469742248084071822270484127392042253840502879592777527398070665788556928215941120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1218502811296412439640087109342461520475633048143975655701122430727686012674354693388199623496229388283169497684693702745712241437676181609217242103283712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4586501009439363538355661762972823403172124340200478383884957442448078253691895761699771140241076469365322736915793664875471867924515844854038954047526480449079 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 12776928038579469703080439807658809312942573990906174171524601539227140884260241469742248084071822270484127392042253840502879592777527398070665788556928215941120) * (1218502811296412439640087109342461520475633048143975655701122430727686012674354693388199623496229388283169497684693702745712241437676181609217242103283712000000000000000000000 : Int) = (4630207907439486102001662033869626710721102459415041723455807795231423767442256545678492331249560390105717638530431704616836862879360383793098722692297286646963505841717661049 : Int) * 12776928038579469703080439807658809312942573990906174171524601539227140884260241469742248084071822270484127392042253840502879592777527398070665788556928215941120 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) + ((q11EdgeS004G012082F04LogK : Rat) * L2.lo)) = N3.frac (4630207907439486102001662033869626710721102459415041723455807795231423767442256545678492331249560390105717638530431704616836862879360383793098722692297286646963505841717661049) (1218502811296412439640087109342461520475633048143975655701122430727686012674354693388199623496229388283169497684693702745712241437676181609217242103283712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-133090022266512087603390016066253571392663733553166056484533349203128812500321766845805413590165310035401182119777365723924820490059962664 : Int) * 1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688 + (586488418654856445182834475860826460403542913107988078652448960411383410127497468388512308314653627016564528440232110466206776463520432958449504660999 : Int) * 370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345) * (89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840 : Int) = (-32105507001561818716455423370697971477513959737013628245316013445367162130591095217873676458951181370945360186588457525702770924188865502991025052903239850433663 : Int) * 370757934068027802146735510053752067175157694612248437802044819647130913809795506277377791655426449395811851891739648757066863420004142345 * 1626154477637387053119328702792939367101782144297149440012222014083454294360394368876286119790959198061616213532650488791275584535321668845357463998154500210688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) = N3.frac (-32105507001561818716455423370697971477513959737013628245316013445367162130591095217873676458951181370945360186588457525702770924188865502991025052903239850433663) (89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (767895730777 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-32105507001561818716455423370697971477513959737013628245316013445367162130591095217873676458951181370945360186588457525702770924188865502991025052903239850433663 : Int) * 767895730777 + (1 : Int) * 89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840) * (89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840 : Int) = (-32105507001445346527998850760910434098124319008831890378198126363940008018787802287310482569019544318983083007994562331134051013865070908081825217214550204783743 : Int) * 89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840 * 767895730777 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) + ((q11EdgeS004G012082F04LogUp - q11EdgeS004G012082F04LogDown) / q11EdgeS004G012082F04LogDown)) = N3.frac (-32105507001445346527998850760910434098124319008831890378198126363940008018787802287310482569019544318983083007994562331134051013865070908081825217214550204783743) (89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8529519679074887077480609765397230643329431337007829589907857015093802088720482853717397364473605717982186483792855919219985690063733271264520694722985984000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-32105507001445346527998850760910434098124319008831890378198126363940008018787802287310482569019544318983083007994562331134051013865070908081825217214550204783743 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840) * (8529519679074887077480609765397230643329431337007829589907857015093802088720482853717397364473605717982186483792855919219985690063733271264520694722985984000000000000000000000 : Int) = (32411455358240018726682858121433363561543110000452442513956829249314840093434020355618611293894830093516145617268088027513111928483342002194769710657183998498690254232724824497 : Int) * 89438496270056287921563078653611665190598017936343219200672210774589986189821690288195736588502755893388891744295776883520157149442691786494660519898497511587840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) + ((q11EdgeS004G012082F04LogUp - q11EdgeS004G012082F04LogDown) / q11EdgeS004G012082F04LogDown)) + ((q11EdgeS004G012082F04LogK : Rat) * L2.hi)) = N3.frac (32411455358240018726682858121433363561543110000452442513956829249314840093434020355618611293894830093516145617268088027513111928483342002194769710657183998498690254232724824497) (8529519679074887077480609765397230643329431337007829589907857015093802088720482853717397364473605717982186483792855919219985690063733271264520694722985984000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1218502811296412439640087109342461520475633048143975655701122430727686012674354693388199623496229388283169497684693702745712241437676181609217242103283712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4178051446457 : Int) * 1218502811296412439640087109342461520475633048143975655701122430727686012674354693388199623496229388283169497684693702745712241437676181609217242103283712000000000000000000000 ≤ (4630207907439486102001662033869626710721102459415041723455807795231423767442256545678492331249560390105717638530431704616836862879360383793098722692297286646963505841717661049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1199191415662443047660835078365856484020094643182078755636108835875505005915830322253137407582557755193102789534490687352262108911345489305344907062704971694670507793421697024 rfl
  have hInt115 : (4630207907439486102001662033869626710721102459415041723455807795231423767442256545678492331249560390105717638530431704616836862879360383793098722692297286646963505841717661049 : Int) * 1099511627776 < ((4178051446457 : Int)+1) * 1218502811296412439640087109342461520475633048143975655701122430727686012674354693388199623496229388283169497684693702745712241437676181609217242103283712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19311395633969391979252030976605036455538404961896900065013594852181006758524371135062215913671633090066708150203015393450132526330692303872335040578740305329492206578302975 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) + ((q11EdgeS004G012082F04LogK : Rat) * L2.lo))) = N3.frac (4178051446457) 1099511627776 := root129_rdn_cert (4178051446457 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8529519679074887077480609765397230643329431337007829589907857015093802088720482853717397364473605717982186483792855919219985690063733271264520694722985984000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4178051447253 : Int)-1) * 8529519679074887077480609765397230643329431337007829589907857015093802088720482853717397364473605717982186483792855919219985690063733271264520694722985984000000000000000000000 < (32411455358240018726682858121433363561543110000452442513956829249314840093434020355618611293894830093516145617268088027513111928483342002194769710657183998498690254232724824497 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4393670123457889727915363831696013603165399625827271267307338530913758991914624341203267902590771213789045834822754336491153608847216450664843215523945667450545710580390428671 rfl
  have hInt119 : (32411455358240018726682858121433363561543110000452442513956829249314840093434020355618611293894830093516145617268088027513111928483342002194769710657183998498690254232724824497 : Int) * 1099511627776 ≤ (4178051447253 : Int) * 8529519679074887077480609765397230643329431337007829589907857015093802088720482853717397364473605717982186483792855919219985690063733271264520694722985984000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4135849555616997349565245933701217040164031711180558322600518484180043096805858512514129461882834504193140648970101582728832081216516820599677479199040316549454289419609571328 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) + ((q11EdgeS004G012082F04LogUp - q11EdgeS004G012082F04LogDown) / q11EdgeS004G012082F04LogDown)) + ((q11EdgeS004G012082F04LogK : Rat) * L2.hi))) = N3.frac (4178051447253) 1099511627776 := root129_rup_cert (4178051447253 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082F04LogPositive.lo = N3.frac (4178051446457) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G012082F04LogPositive.hi = N3.frac (4178051447253) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4178051446457 : Int) * 1099511627776 = (4178051446457 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) + ((q11EdgeS004G012082F04LogK : Rat) * L2.lo))) = q11EdgeS004G012082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4178051447253 : Int) * 1099511627776 = (4178051447253 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082F04LogY * q11EdgeS004G012082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082F04LogY) * q11EdgeS004G012082F04LogP6) / ((1 : Rat) - (q11EdgeS004G012082F04LogY ^ 2))))) + ((q11EdgeS004G012082F04LogUp - q11EdgeS004G012082F04LogDown) / q11EdgeS004G012082F04LogDown)) + ((q11EdgeS004G012082F04LogK : Rat) * L2.hi))) = q11EdgeS004G012082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082F04LogValue : QI := ⟨((4178051446457 : Rat) / 1099511627776), ((4178051447253 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082F04LogValue_exact : logI q11EdgeS004G012082F04LogArgument = q11EdgeS004G012082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082F04LogArgument q11EdgeS004G012082F04LogK q11EdgeS004G012082F04LogPositive q11EdgeS004G012082F04LogValue q11EdgeS004G012082F04LogK_exact q11EdgeS004G012082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F04LogArgument = N3.frac (1380259387540085250076359930850112860932447641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (1380259387540085250076359930850112860932447641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1380259387540085250076359930850112860932447640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F04LogPositive.lo = N3.frac (4178051446457) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082F04LogPositive.hi = N3.frac (4178051447253) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G012082F04LogValue.lo = N3.frac (4178051446457) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082F04LogValue.hi = N3.frac (4178051447253) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4178051446457 : Int) * 1099511627776 = (4178051446457 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082F04LogPositive.lo = q11EdgeS004G012082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4178051447253 : Int) * 1099511627776 = (4178051447253 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G012082F04LogPositive.hi = q11EdgeS004G012082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082F04AtanMagnitude : Rat := ((36954769459659184711621 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082F04AtanReduced : Rat := ((3821570583350000000000 : Rat) / 36954769459659184711621)
def q11EdgeS004G012082F04AtanRatio : Rat := ((3821570583350000000000 : Rat) / 36954769459659184711621)
def q11EdgeS004G012082F04AtanDown : Rat := ((113702814391 : Rat) / 1099511627776)
def q11EdgeS004G012082F04AtanUp : Rat := ((14212851799 : Rat) / 137438953472)
def q11EdgeS004G012082F04AtanIndex : Nat := 0
theorem q11EdgeS004G012082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082F04AtanArgument = q11EdgeS004G012082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082F04AtanArgument = N3.frac (36954769459659184711621) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (36954769459659184711621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36954769459659184711621 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082F04AtanMagnitude = N3.frac (36954769459659184711621) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36954769459659184711621 : Int) * 3821570583350000000000 = (36954769459659184711621 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082F04AtanArgument = q11EdgeS004G012082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082F04AtanMagnitude = q11EdgeS004G012082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G012082F04AtanMagnitude = N3.frac (36954769459659184711621) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (36954769459659184711621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33133198876309184711620 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (36954769459659184711621 : Int) = (3821570583350000000000 : Int) * 1 * (36954769459659184711621 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082F04AtanMagnitude) = N3.frac (3821570583350000000000) (36954769459659184711621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082F04AtanReduced = N3.frac (3821570583350000000000) (36954769459659184711621) := rfl
  have hInt14 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 36954769459659184711621 = (3821570583350000000000 : Int) * 36954769459659184711621 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082F04AtanMagnitude) = q11EdgeS004G012082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082F04AtanIndex_exact : atIdx q11EdgeS004G012082F04AtanReduced = q11EdgeS004G012082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G012082F04AtanReduced = N3.frac (3821570583350000000000) (36954769459659184711621) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (36954769459659184711621 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36954769459659184711620 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3821570583350000000000 : Int) * 8 < (1 : Int) * 36954769459659184711621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6382204792859184711620 rfl
  have hBridge13 : q11EdgeS004G012082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G012082F04AtanIndex]
theorem q11EdgeS004G012082F04AtanRatio_exact : (q11EdgeS004G012082F04AtanReduced - (q11EdgeS004G012082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082F04AtanReduced * ((q11EdgeS004G012082F04AtanIndex : Rat) / 4)) = q11EdgeS004G012082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G012082F04AtanReduced = N3.frac (3821570583350000000000) (36954769459659184711621) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G012082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G012082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G012082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 1 - (0 : Int) * 36954769459659184711621) * (36954769459659184711621 : Int) = (3821570583350000000000 : Int) * 36954769459659184711621 * 1 := rfl
  have hBridge16 : (q11EdgeS004G012082F04AtanReduced - ((q11EdgeS004G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (3821570583350000000000) (36954769459659184711621) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 36954769459659184711621 * 1 := rfl
  have hBridge22 : (q11EdgeS004G012082F04AtanReduced * ((q11EdgeS004G012082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082F04AtanReduced * ((q11EdgeS004G012082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3821570583350000000000 : Int) * 1 * (36954769459659184711621 : Int) = (3821570583350000000000 : Int) * 36954769459659184711621 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082F04AtanReduced - ((q11EdgeS004G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F04AtanReduced * ((q11EdgeS004G012082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3821570583350000000000) (36954769459659184711621) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082F04AtanRatio = N3.frac (3821570583350000000000) (36954769459659184711621) := rfl
  have hInt35 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (36954769459659184711621 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3821570583350000000000 : Int) * 36954769459659184711621 = (3821570583350000000000 : Int) * 36954769459659184711621 := rfl
  have hBridge38 : ((q11EdgeS004G012082F04AtanReduced - ((q11EdgeS004G012082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082F04AtanReduced * ((q11EdgeS004G012082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082F04AtanDown_exact : rdn q11EdgeS004G012082F04AtanRatio = q11EdgeS004G012082F04AtanDown := by
  have hBridge1 : q11EdgeS004G012082F04AtanRatio = N3.frac (3821570583350000000000) (36954769459659184711621) := rfl
  have hInt2 : 0 < (36954769459659184711621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (113702814391 : Int) * 36954769459659184711621 ≤ (3821570583350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26212741745772576262189 rfl
  have hInt4 : (3821570583350000000000 : Int) * 1099511627776 < ((113702814391 : Int)+1) * 36954769459659184711621 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10742027713886608449431 rfl
  have hBridge5 : (rdn q11EdgeS004G012082F04AtanRatio) = N3.frac (113702814391) 1099511627776 := root129_rdn_cert (113702814391 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113702814391 : Int) * 1099511627776 = (113702814391 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082F04AtanRatio) = q11EdgeS004G012082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082F04AtanUp_exact : rup q11EdgeS004G012082F04AtanRatio = q11EdgeS004G012082F04AtanUp := by
  have hBridge1 : q11EdgeS004G012082F04AtanRatio = N3.frac (3821570583350000000000) (36954769459659184711621) := rfl
  have hInt2 : 0 < (36954769459659184711621 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((113702814392 : Int)-1) * 36954769459659184711621 < (3821570583350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26212741745772576262188 rfl
  have hInt4 : (3821570583350000000000 : Int) * 1099511627776 ≤ (113702814392 : Int) * 36954769459659184711621 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10742027713886608449432 rfl
  have hBridge5 : (rup q11EdgeS004G012082F04AtanRatio) = N3.frac (113702814392) 1099511627776 := root129_rup_cert (113702814392 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082F04AtanUp = N3.frac (14212851799) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (113702814392 : Int) * 137438953472 = (14212851799 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082F04AtanRatio) = q11EdgeS004G012082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082F04AtanH0 : Rat := ((8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G012082F04AtanH1 : Rat := ((2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G012082F04AtanH2 : Rat := ((1215149215210656182186511941499991933354490177184231227025758096966442645493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G012082F04AtanH3 : Rat := ((143495728844369401994527178524313121699282629591455 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G012082F04AtanH4 : Rat := ((13181829045757013151460007 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G012082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082F04AtanP1 : Rat := ((12928330000434196700881 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G012082F04AtanP2 : Rat := ((167141716600126876467990244235055944586176161 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G012082F04AtanP3 : Rat := ((2160863269045490682774774475919821617919153568166914841905289897841 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G012082F04AtanP4 : Rat := ((27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G012082F04AtanP5 : Rat := ((361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G012082F04AtanP6 : Rat := ((4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G012082F04AtanH6_exact : hsum (-q11EdgeS004G012082F04AtanDown ^ 2) 6 0 = q11EdgeS004G012082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge8 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (-12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082F04AtanH5_exact : hsum (-q11EdgeS004G012082F04AtanDown ^ 2) 5 1 = q11EdgeS004G012082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge8 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (-12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12928330000434196700881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH6)) = q11EdgeS004G012082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F04AtanDown ^ 2) 5 0 q11EdgeS004G012082F04AtanH6 q11EdgeS004G012082F04AtanH5 q11EdgeS004G012082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_30d8d403a0e47241 : q11EdgeS004G012082F04AtanH4 = N3.frac (13181829045757013151460007) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanH4_exact : hsum (-q11EdgeS004G012082F04AtanDown ^ 2) 4 2 = q11EdgeS004G012082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge8 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (-12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F04AtanH4 = N3.frac (13181829045757013151460007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_30d8d403a0e47241
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12928330000434196700881 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12928330000434196700881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH5) = N3.frac (-12928330000434196700881) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12928330000434196700881 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13181829045757013151460007 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH5)) = N3.frac (13181829045757013151460007) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13181829045757013151460007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13181829045757013151460007 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH5)) = q11EdgeS004G012082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F04AtanDown ^ 2) 4 1 q11EdgeS004G012082F04AtanH5 q11EdgeS004G012082F04AtanH4 q11EdgeS004G012082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d62de6e77e72322b : q11EdgeS004G012082F04AtanH3 = N3.frac (143495728844369401994527178524313121699282629591455) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanH3_exact : hsum (-q11EdgeS004G012082F04AtanDown ^ 2) 3 3 = q11EdgeS004G012082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge8 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (-12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F04AtanH3 = N3.frac (143495728844369401994527178524313121699282629591455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d62de6e77e72322b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F04AtanH4 = N3.frac (13181829045757013151460007) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_30d8d403a0e47241
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-12928330000434196700881 : Int) * (13181829045757013151460007 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-170419035912855272519659987799842463807813166167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH4) = N3.frac (-170419035912855272519659987799842463807813166167) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-170419035912855272519659987799842463807813166167 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143495728844369401994527178524313121699282629591455 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH4)) = N3.frac (143495728844369401994527178524313121699282629591455) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143495728844369401994527178524313121699282629591455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143495728844369401994527178524313121699282629591455 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH4)) = q11EdgeS004G012082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F04AtanDown ^ 2) 3 2 q11EdgeS004G012082F04AtanH4 q11EdgeS004G012082F04AtanH3 q11EdgeS004G012082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_429560eefa426d77 : q11EdgeS004G012082F04AtanH2 = N3.frac (1215149215210656182186511941499991933354490177184231227025758096966442645493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanH2_exact : hsum (-q11EdgeS004G012082F04AtanDown ^ 2) 2 4 = q11EdgeS004G012082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge8 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (-12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F04AtanH2 = N3.frac (1215149215210656182186511941499991933354490177184231227025758096966442645493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_429560eefa426d77
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F04AtanH3 = N3.frac (143495728844369401994527178524313121699282629591455) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d62de6e77e72322b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-12928330000434196700881 : Int) * (143495728844369401994527178524313121699282629591455 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1855160136152831642942645302970119622791232670114542190503000105868571855 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH3) = N3.frac (-1855160136152831642942645302970119622791232670114542190503000105868571855) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1855160136152831642942645302970119622791232670114542190503000105868571855 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1215149215210656182186511941499991933354490177184231227025758096966442645493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH3)) = N3.frac (1215149215210656182186511941499991933354490177184231227025758096966442645493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1215149215210656182186511941499991933354490177184231227025758096966442645493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1215149215210656182186511941499991933354490177184231227025758096966442645493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH3)) = q11EdgeS004G012082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F04AtanDown ^ 2) 2 3 q11EdgeS004G012082F04AtanH3 q11EdgeS004G012082F04AtanH2 q11EdgeS004G012082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c7e6e5d0d58d339c : q11EdgeS004G012082F04AtanH1 = N3.frac (2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanH1_exact : hsum (-q11EdgeS004G012082F04AtanDown ^ 2) 1 5 = q11EdgeS004G012082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge8 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (-12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F04AtanH1 = N3.frac (2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7e6e5d0d58d339c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F04AtanH2 = N3.frac (1215149215210656182186511941499991933354490177184231227025758096966442645493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_429560eefa426d77
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12928330000434196700881 : Int) * (1215149215210656182186511941499991933354490177184231227025758096966442645493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-15709850054011996420169951106393161077761062560346844557695033514665012138717318980839766443779333 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH2) = N3.frac (-15709850054011996420169951106393161077761062560346844557695033514665012138717318980839766443779333) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-15709850054011996420169951106393161077761062560346844557695033514665012138717318980839766443779333 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH2)) = N3.frac (2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH2)) = q11EdgeS004G012082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F04AtanDown ^ 2) 1 4 q11EdgeS004G012082F04AtanH2 q11EdgeS004G012082F04AtanH1 q11EdgeS004G012082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f67fa174639c3f70 : q11EdgeS004G012082F04AtanH0 = N3.frac (8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanH0_exact : hsum (-q11EdgeS004G012082F04AtanDown ^ 2) 0 6 = q11EdgeS004G012082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge8 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (-12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082F04AtanH0 = N3.frac (8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f67fa174639c3f70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082F04AtanH1 = N3.frac (2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c7e6e5d0d58d339c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-12928330000434196700881 : Int) * (2451355176434639148746080119519439531288362660761587104731138023519998771137922516295681443967965947 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-31691928669219608676203891986102029891417520453635429456479661755382078469190576254254207401298164035657131072035552899307 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH1) = N3.frac (-31691928669219608676203891986102029891417520453635429456479661755382078469190576254254207401298164035657131072035552899307) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-31691928669219608676203891986102029891417520453635429456479661755382078469190576254254207401298164035657131072035552899307 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH1)) = N3.frac (8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082F04AtanDown ^ 2)) * q11EdgeS004G012082F04AtanH1)) = q11EdgeS004G012082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082F04AtanDown ^ 2) 0 5 q11EdgeS004G012082F04AtanH1 q11EdgeS004G012082F04AtanH0 q11EdgeS004G012082F04AtanH1_exact hBridge33
theorem q11EdgeS004G012082F04AtanP0_exact : (q11EdgeS004G012082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b2d87f9098aa25bd : q11EdgeS004G012082F04AtanP1 = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanP1_exact : (q11EdgeS004G012082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G012082F04AtanP1 = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2d87f9098aa25bd
  have hBridge2 : q11EdgeS004G012082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge10 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12928330000434196700881 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F04AtanP0 * (q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12928330000434196700881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12928330000434196700881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F04AtanP0 * (q11EdgeS004G012082F04AtanDown ^ 2)) = q11EdgeS004G012082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04AtanDown ^ 2) 0 q11EdgeS004G012082F04AtanP0 q11EdgeS004G012082F04AtanP1 q11EdgeS004G012082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6669ddee4d986385 : q11EdgeS004G012082F04AtanP2 = N3.frac (167141716600126876467990244235055944586176161) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanP2_exact : (q11EdgeS004G012082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G012082F04AtanP2 = N3.frac (167141716600126876467990244235055944586176161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6669ddee4d986385
  have hBridge2 : q11EdgeS004G012082F04AtanP1 = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b2d87f9098aa25bd
  have hBridge3 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge10 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12928330000434196700881 : Int) * (12928330000434196700881 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (167141716600126876467990244235055944586176161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F04AtanP1 * (q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (167141716600126876467990244235055944586176161) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (167141716600126876467990244235055944586176161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (167141716600126876467990244235055944586176161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F04AtanP1 * (q11EdgeS004G012082F04AtanDown ^ 2)) = q11EdgeS004G012082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04AtanDown ^ 2) 1 q11EdgeS004G012082F04AtanP1 q11EdgeS004G012082F04AtanP2 q11EdgeS004G012082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0bdc08917862f89f : q11EdgeS004G012082F04AtanP3 = N3.frac (2160863269045490682774774475919821617919153568166914841905289897841) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanP3_exact : (q11EdgeS004G012082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G012082F04AtanP3 = N3.frac (2160863269045490682774774475919821617919153568166914841905289897841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bdc08917862f89f
  have hBridge2 : q11EdgeS004G012082F04AtanP2 = N3.frac (167141716600126876467990244235055944586176161) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6669ddee4d986385
  have hBridge3 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge10 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (167141716600126876467990244235055944586176161 : Int) * (12928330000434196700881 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2160863269045490682774774475919821617919153568166914841905289897841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F04AtanP2 * (q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (2160863269045490682774774475919821617919153568166914841905289897841) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2160863269045490682774774475919821617919153568166914841905289897841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2160863269045490682774774475919821617919153568166914841905289897841 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F04AtanP2 * (q11EdgeS004G012082F04AtanDown ^ 2)) = q11EdgeS004G012082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04AtanDown ^ 2) 2 q11EdgeS004G012082F04AtanP2 q11EdgeS004G012082F04AtanP3 q11EdgeS004G012082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c5c7fd6b1883b41b : q11EdgeS004G012082F04AtanP4 = N3.frac (27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanP4_exact : (q11EdgeS004G012082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G012082F04AtanP4 = N3.frac (27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5c7fd6b1883b41b
  have hBridge2 : q11EdgeS004G012082F04AtanP3 = N3.frac (2160863269045490682774774475919821617919153568166914841905289897841) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0bdc08917862f89f
  have hBridge3 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge10 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2160863269045490682774774475919821617919153568166914841905289897841 : Int) * (12928330000434196700881 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F04AtanP3 * (q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F04AtanP3 * (q11EdgeS004G012082F04AtanDown ^ 2)) = q11EdgeS004G012082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04AtanDown ^ 2) 3 q11EdgeS004G012082F04AtanP3 q11EdgeS004G012082F04AtanP4 q11EdgeS004G012082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1ef470aa6b4f6f62 : q11EdgeS004G012082F04AtanP5 = N3.frac (361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanP5_exact : (q11EdgeS004G012082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G012082F04AtanP5 = N3.frac (361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ef470aa6b4f6f62
  have hBridge2 : q11EdgeS004G012082F04AtanP4 = N3.frac (27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c5c7fd6b1883b41b
  have hBridge3 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge10 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27936353428037128261312084844639138629805922974313890349527490312046086091904459724697921 : Int) * (12928330000434196700881 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F04AtanP4 * (q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F04AtanP4 * (q11EdgeS004G012082F04AtanDown ^ 2)) = q11EdgeS004G012082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04AtanDown ^ 2) 4 q11EdgeS004G012082F04AtanP4 q11EdgeS004G012082F04AtanP5 q11EdgeS004G012082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_14f5537d1c17dfae : q11EdgeS004G012082F04AtanP6 = N3.frac (4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanP6_exact : (q11EdgeS004G012082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G012082F04AtanP6 = N3.frac (4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14f5537d1c17dfae
  have hBridge2 : q11EdgeS004G012082F04AtanP5 = N3.frac (361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1ef470aa6b4f6f62
  have hBridge3 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (113702814391 : Int) * (113702814391 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12928330000434196700881 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082F04AtanDown ^ 2) = (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanDown) := pow_two q11EdgeS004G012082F04AtanDown
  have hBridge10 : (q11EdgeS004G012082F04AtanDown ^ 2) = N3.frac (12928330000434196700881) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361170396126425118907668201798132670029757081598542832551267032920231996455257283586537287976644574812519568401 : Int) * (12928330000434196700881 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082F04AtanP5 * (q11EdgeS004G012082F04AtanDown ^ 2)) = N3.frac (4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082F04AtanP5 * (q11EdgeS004G012082F04AtanDown ^ 2)) = q11EdgeS004G012082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082F04AtanDown ^ 2) 5 q11EdgeS004G012082F04AtanP5 q11EdgeS004G012082F04AtanP6 q11EdgeS004G012082F04AtanP5_exact hBridge19
def q11EdgeS004G012082F04AtanSeries : QI := ⟨((15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Rat) / (45045 * 2 ^ 520)), ((15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G012082F04AtanShifted : QI := ⟨((15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Rat) / (45045 * 2 ^ 520)), ((15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G012082F04AtanPositive : QI := ⟨((4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G012082F04AtanValue : QI := ⟨((201726093233 : Rat) / 137438953472), ((806904372933 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_25849c1f85e3ad33 : q11EdgeS004G012082F04AtanSeries.lo = N3.frac (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1bfca8a579dd7b9 : q11EdgeS004G012082F04AtanSeries.hi = N3.frac (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanSeries_exact : atser q11EdgeS004G012082F04AtanRatio = q11EdgeS004G012082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082F04AtanRatio q11EdgeS004G012082F04AtanDown q11EdgeS004G012082F04AtanUp q11EdgeS004G012082F04AtanH0 q11EdgeS004G012082F04AtanP6 q11EdgeS004G012082F04AtanSeries
    q11EdgeS004G012082F04AtanDown_exact q11EdgeS004G012082F04AtanUp_exact q11EdgeS004G012082F04AtanH0_exact q11EdgeS004G012082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F04AtanDown = N3.frac (113702814391) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082F04AtanUp = N3.frac (14212851799) (137438953472) := rfl
  have hBridge6 : q11EdgeS004G012082F04AtanH0 = N3.frac (8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f67fa174639c3f70
  have hBridge7 : q11EdgeS004G012082F04AtanP6 = N3.frac (4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_14f5537d1c17dfae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (113702814391 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113702814391 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G012082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (113702814391 : Int) * (8915803898901918654481556039004334114661013051699624042501755008657961931819164163137466941714379421889747359813534511648533 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (1013751995863398985484296826635774958283850478901430839589058145041190843537978219817978247891648498742879826518760606947645975126438403 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanH0) = N3.frac (1013751995863398985484296826635774958283850478901430839589058145041190843537978219817978247891648498742879826518760606947645975126438403) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (113702814391 : Int) * (4669330067509964651981551731767050209599148328016153567285456131304351888722818749208346415328413677592089213909623315694968216461281 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (530915969996401010367229286913273528431629608852098694310810748211471647534000946287571390650116817691719035699078995313190968288941344381094871 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanP6) = N3.frac (530915969996401010367229286913273528431629608852098694310810748211471647534000946287571390650116817691719035699078995313190968288941344381094871) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (530915969996401010367229286913273528431629608852098694310810748211471647534000946287571390650116817691719035699078995313190968288941344381094871 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (530915969996401010367229286913273528431629608852098694310810748211471647534000946287571390650116817691719035699078995313190968288941344381094871 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanP6) / (13 : Rat)) = N3.frac (530915969996401010367229286913273528431629608852098694310810748211471647534000946287571390650116817691719035699078995313190968288941344381094871) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1013751995863398985484296826635774958283850478901430839589058145041190843537978219817978247891648498742879826518760606947645975126438403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (530915969996401010367229286913273528431629608852098694310810748211471647534000946287571390650116817691719035699078995313190968288941344381094871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanH0) - ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanP6) / (13 : Rat))) = N3.frac (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1013751995863398985484296826635774958283850478901430839589058145041190843537978219817978247891648498742879826518760606947645975126438403 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (530915969996401010367229286913273528431629608852098694310810748211471647534000946287571390650116817691719035699078995313190968288941344381094871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15932162512308474805756257656887019655829329208589946497142163542463638251745084684272997396653503041433029646808836892742890728949815245410099852030820033528079 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanH0) + ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanP6) / (13 : Rat))) = N3.frac (15932162512308474805756257656887019655829329208589946497142163542463638251745084684272997396653503041433029646808836892742890728949815245410099852030820033528079) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14212851799 : Int) * 1099511627776 - (113702814391 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G012082F04AtanUp - q11EdgeS004G012082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((15932162512308474805756257656887019655829329208589946497142163542463638251745084684272997396653503041433029646808836892742890728949815245410099852030820033528079 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanH0) + ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F04AtanUp - q11EdgeS004G012082F04AtanDown)) = N3.frac (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G012082F04AtanSeries.lo = N3.frac (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25849c1f85e3ad33
  have hBridge52 : q11EdgeS004G012082F04AtanSeries.hi = N3.frac (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1bfca8a579dd7b9
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanH0) - ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanP6) / (13 : Rat))) = q11EdgeS004G012082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanH0) + ((q11EdgeS004G012082F04AtanDown * q11EdgeS004G012082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G012082F04AtanUp - q11EdgeS004G012082F04AtanDown)) = q11EdgeS004G012082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ead8cc2e04e83096 : q11EdgeS004G012082F04AtanShifted.lo = N3.frac (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_193095e141f18ac5 : q11EdgeS004G012082F04AtanShifted.hi = N3.frac (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanShifted_exact : atanS q11EdgeS004G012082F04AtanReduced = q11EdgeS004G012082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082F04AtanReduced q11EdgeS004G012082F04AtanRatio q11EdgeS004G012082F04AtanIndex q11EdgeS004G012082F04AtanSeries q11EdgeS004G012082F04AtanShifted
    q11EdgeS004G012082F04AtanIndex_exact q11EdgeS004G012082F04AtanRatio_exact q11EdgeS004G012082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F04AtanSeries.lo = N3.frac (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_25849c1f85e3ad33
  have hBridge5 : q11EdgeS004G012082F04AtanSeries.hi = N3.frac (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1bfca8a579dd7b9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G012082F04AtanSeries.lo) = N3.frac (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G012082F04AtanSeries.hi) = N3.frac (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G012082F04AtanShifted.lo = N3.frac (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ead8cc2e04e83096
  have hBridge17 : q11EdgeS004G012082F04AtanShifted.hi = N3.frac (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_193095e141f18ac5
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G012082F04AtanSeries.lo) = q11EdgeS004G012082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G012082F04AtanSeries.hi) = q11EdgeS004G012082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G012082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bcc73bf91661469c : q11EdgeS004G012082F04AtanPositive.lo = N3.frac (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0df7f8744e68f48 : q11EdgeS004G012082F04AtanPositive.hi = N3.frac (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082F04AtanPositive_exact : atanP q11EdgeS004G012082F04AtanMagnitude = q11EdgeS004G012082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082F04AtanMagnitude q11EdgeS004G012082F04AtanReduced q11EdgeS004G012082F04AtanShifted q11EdgeS004G012082F04AtanPositive
    q11EdgeS004G012082F04AtanReduced_exact q11EdgeS004G012082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F04AtanMagnitude = N3.frac (36954769459659184711621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (36954769459659184711621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33133198876309184711620 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082F04AtanShifted.lo = N3.frac (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ead8cc2e04e83096
  have hBridge24 : q11EdgeS004G012082F04AtanShifted.hi = N3.frac (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_193095e141f18ac5
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15932162512449093969205241526949603703045362384832392100478507167954088976991409554248133739011822229845524642649731296855254490278140699474573392842441874505999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F04AtanShifted.hi) = N3.frac (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (15932162512304795558084182597885174756871020223037915303952818498512064333259979185755586770095730171695824337262233279825496111512294831999857488514259046072049 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F04AtanShifted.lo) = N3.frac (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082F04AtanPositive.lo = N3.frac (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcc73bf91661469c
  have hBridge46 : q11EdgeS004G012082F04AtanPositive.hi = N3.frac (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0df7f8744e68f48
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082F04AtanShifted.hi) = q11EdgeS004G012082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082F04AtanShifted.lo) = q11EdgeS004G012082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082F04AtanValue_exact : atanI q11EdgeS004G012082F04AtanArgument = q11EdgeS004G012082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082F04AtanArgument q11EdgeS004G012082F04AtanMagnitude q11EdgeS004G012082F04AtanPositive q11EdgeS004G012082F04AtanValue
    q11EdgeS004G012082F04AtanMagnitude_exact q11EdgeS004G012082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F04AtanArgument = N3.frac (36954769459659184711621) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (36954769459659184711621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36954769459659184711621 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082F04AtanPositive.lo = N3.frac (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcc73bf91661469c
  have hBridge10 : q11EdgeS004G012082F04AtanPositive.hi = N3.frac (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0df7f8744e68f48
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1613808745864 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2587009553304755918894079585275355620272781636428332771118514102279195809218090325337769922206731970987183792424785700549053333300685115220212776920351913920112748749737951232 rfl
  have hInt13 : (4328392711833435942062914161536717926419963970912598535979440407596141301606604912693196910155138942048633799597273192718272220764558786721447354416275779003066815031634280557 : Int) * 1099511627776 < ((1613808745864 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 361988045348878291800803012596628455959191182851864297726983091238611127962880981156568103969675084190050021305733167423150493121503035381530893584916924479887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS004G012082F04AtanPositive.lo) = N3.frac (1613808745864) 1099511627776 := root129_rdn_cert (1613808745864 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1613808745866 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2664168985656917210268312405773568243254119071645386682762612344309838254949955534114408504839622880693953485619640261591317331207844354112621114933545264825878453218101428223 rfl
  have hInt17 : (4328392711836188215849346827467768937175555200647611166255270542029494966465363159778578970218624289802527690987529808702276034691873907525288397968708810447335871213750468499 : Int) * 1099511627776 ≤ (1613808745866 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 284828612996717000426570192098415832977853747634810386082884849207968682231015772379929521336784174483280328110878606380886495214343796489122555571723573574121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS004G012082F04AtanPositive.hi) = N3.frac (1613808745866) 1099511627776 := root129_rup_cert (1613808745866 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082F04AtanValue.lo = N3.frac (201726093233) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G012082F04AtanValue.hi = N3.frac (806904372933) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1613808745864 : Int) * 137438953472 = (201726093233 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082F04AtanPositive.lo) = q11EdgeS004G012082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1613808745866 : Int) * 549755813888 = (806904372933 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082F04AtanPositive.hi) = q11EdgeS004G012082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082F04 : EV := ⟨⟨((7690241414745 : Rat) / 1099511627776), ((3845120708697 : Rat) / 549755813888)⟩, ⟨((4178051446457 : Rat) / 2199023255552), ((4178051447253 : Rat) / 2199023255552)⟩, ⟨((201726093233 : Rat) / 137438953472), ((806904372933 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G012082F04AtU_exact : edge q11EdgeS004G012082F04U q11EdgeS004G012082Y = q11EdgeS004G012082F04 := by
  refine q11Edge082_exact q11EdgeS004G012082F04U q11EdgeS004G012082Y q11EdgeS004G012082F04LogArgument q11EdgeS004G012082F04AtanArgument q11EdgeS004G012082F04LogValue q11EdgeS004G012082F04AtanValue q11EdgeS004G012082F04
    q11EdgeS004G012082F04LogArgument_exact q11EdgeS004G012082F04AtanArgument_exact q11EdgeS004G012082F04LogValue_exact q11EdgeS004G012082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082F04U = N3.frac (36954769459659184711621) (5556984104937970645000) := rfl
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
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (36954769459659184711621 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36954769459659184711621 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082F04LogValue.lo = N3.frac (4178051446457) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082F04LogValue.hi = N3.frac (4178051447253) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4178051446457 : Int) * (2199023255552 : Int) = (4178051446457 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.lo) = N3.frac (4178051446457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4178051447253 : Int) * (2199023255552 : Int) = (4178051447253 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.hi) = N3.frac (4178051447253) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082F04AtanValue.lo = N3.frac (201726093233) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G012082F04AtanValue.hi = N3.frac (806904372933) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4178051446457 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1979028190905 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.lo) - (1 : Rat)) = N3.frac (1979028190905) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (36954769459659184711621 : Int) * (1979028190905 : Int) * (2443987455498282601357621854208000 : Int) = (14626906109812132139541308352001401 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.lo) - (1 : Rat))) = N3.frac (14626906109812132139541308352001401) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1193353249755020801444151296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (201726093233 : Int) * (1193353249755020801444151296 : Int) = (1204547662177112964797734375 : Int) * 1111396820987594129 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082F04AtanValue.lo) = N3.frac (1204547662177112964797734375) (1193353249755020801444151296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1193353249755020801444151296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((14626906109812132139541308352001401 : Int) * 1193353249755020801444151296 + (1204547662177112964797734375 : Int) * 2443987455498282601357621854208000) * (2443987455498282601357621854208000 : Int) = (17093819721950859491447068352001401 : Int) * 2443987455498282601357621854208000 * 1193353249755020801444151296 := rfl
  have hBridge57 : ((q11EdgeS004G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F04AtanValue.lo)) = N3.frac (17093819721950859491447068352001401) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4178051447253 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1979028191701 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.hi) - (1 : Rat)) = N3.frac (1979028191701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (36954769459659184711621 : Int) * (1979028191701 : Int) * (12219937277491413006788109271040000 : Int) = (73134530578476657187595252790457321 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.hi) - (1 : Rat))) = N3.frac (73134530578476657187595252790457321) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (806904372933 : Int) * (4773412999020083205776605184 : Int) = (4818190648714423063227421875 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082F04AtanValue.hi) = N3.frac (4818190648714423063227421875) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((73134530578476657187595252790457321 : Int) * 4773412999020083205776605184 + (4818190648714423063227421875 : Int) * 12219937277491413006788109271040000) * (12219937277491413006788109271040000 : Int) = (85469098639185580229457452790457321 : Int) * 12219937277491413006788109271040000 * 4773412999020083205776605184 := rfl
  have hBridge77 : ((q11EdgeS004G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F04AtanValue.hi)) = N3.frac (85469098639185580229457452790457321) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2443987455498282601357621854208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7690241414745 : Int) * 2443987455498282601357621854208000 ≤ (17093819721950859491447068352001401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1535716540968927658934109445554176 rfl
  have hInt80 : (17093819721950859491447068352001401 : Int) * 1099511627776 < ((7690241414745 : Int)+1) * 2443987455498282601357621854208000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 908270914529354942423512408653823 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F04AtanValue.lo))) = N3.frac (7690241414745) 1099511627776 := root129_rdn_cert (7690241414745 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (12219937277491413006788109271040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7690241417394 : Int)-1) * 12219937277491413006788109271040000 < (85469098639185580229457452790457321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9322300329262132029188844967428095 rfl
  have hInt84 : (85469098639185580229457452790457321 : Int) * 1099511627776 ≤ (7690241417394 : Int) * 12219937277491413006788109271040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2897636948229280977599264303611904 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F04AtanValue.hi))) = N3.frac (7690241417394) 1099511627776 := root129_rup_cert (7690241417394 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082F04.g.lo = N3.frac (7690241414745) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7690241414745 : Int) * 1099511627776 = (7690241414745 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F04AtanValue.lo))) = q11EdgeS004G012082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082F04.g.hi = N3.frac (3845120708697) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7690241417394 : Int) * 549755813888 = (3845120708697 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082F04AtanValue.hi))) = q11EdgeS004G012082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082F04.l.lo = N3.frac (4178051446457) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4178051446457 : Int) * 2199023255552 = (4178051446457 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.lo) = q11EdgeS004G012082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082F04.l.hi = N3.frac (4178051447253) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4178051447253 : Int) * 2199023255552 = (4178051447253 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082F04LogValue.hi) = q11EdgeS004G012082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082F04.a.lo = N3.frac (201726093233) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (201726093233 : Int) * 137438953472 = (201726093233 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G012082F04AtanValue.lo = q11EdgeS004G012082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082F04.a.hi = N3.frac (806904372933) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (806904372933 : Int) * 549755813888 = (806904372933 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G012082F04AtanValue.hi = q11EdgeS004G012082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082F04_exact : edge (q11EdgeS004G012082X + frequencyEdge 4) q11EdgeS004G012082Y = q11EdgeS004G012082F04 := by
  rw [q11EdgeS004G012082F04U_exact]
  exact q11EdgeS004G012082F04AtU_exact

end Li2Lean.P0.Q11Data
end
