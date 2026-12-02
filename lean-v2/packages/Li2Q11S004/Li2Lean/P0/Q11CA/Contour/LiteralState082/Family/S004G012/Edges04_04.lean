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
def q11EdgeS004G012082P04U : Rat := ((7780602908734838825371 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082P04LogArgument : Rat := ((75142183346939093964948301657008631033287641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082P04AtanArgument : Rat := ((7780602908734838825371 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082P04U_exact : q11EdgeS004G012082X - pinnedEdge 4 = q11EdgeS004G012082P04U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (24 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (7780602908734838825371 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 4) = N3.frac (7780602908734838825371) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P04U = N3.frac (7780602908734838825371) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7780602908734838825371 : Int) * 5556984104937970645000 = (7780602908734838825371 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 4) = q11EdgeS004G012082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P04LogArgument_exact : q11EdgeS004G012082P04U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P04LogArgument := by
  have hBridge1 : q11EdgeS004G012082P04U = N3.frac (7780602908734838825371) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7780602908734838825371 : Int) * (7780602908734838825371 : Int) * (30880072342533258745447043090881716025000000 : Int) = (60537781623413034667725801657008631033287641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082P04U * q11EdgeS004G012082P04U) = N3.frac (60537781623413034667725801657008631033287641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04U ^ 2) = (q11EdgeS004G012082P04U * q11EdgeS004G012082P04U) := pow_two q11EdgeS004G012082P04U
  have hBridge8 : (q11EdgeS004G012082P04U ^ 2) = N3.frac (60537781623413034667725801657008631033287641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((60537781623413034667725801657008631033287641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (75142183346939093964948301657008631033287641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P04U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (75142183346939093964948301657008631033287641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P04LogArgument = N3.frac (75142183346939093964948301657008631033287641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75142183346939093964948301657008631033287641 : Int) * 30880072342533258745447043090881716025000000 = (75142183346939093964948301657008631033287641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082P04U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P04AtanArgument_exact : q11EdgeS004G012082P04U / q11EdgeS004G012082Y = q11EdgeS004G012082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P04U = N3.frac (7780602908734838825371) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7780602908734838825371 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (7780602908734838825371 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P04U / q11EdgeS004G012082Y) = N3.frac (7780602908734838825371) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P04AtanArgument = N3.frac (7780602908734838825371) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7780602908734838825371 : Int) * 3821570583350000000000 = (7780602908734838825371 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P04U / q11EdgeS004G012082Y) = q11EdgeS004G012082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P04LogK : Int := 1
def q11EdgeS004G012082P04LogDown : Rat := ((1337751145949 : Rat) / 1099511627776)
def q11EdgeS004G012082P04LogUp : Rat := ((668875572975 : Rat) / 549755813888)
def q11EdgeS004G012082P04LogY : Rat := ((238239518173 : Rat) / 2437262773725)
theorem q11EdgeS004G012082P04LogK_exact : logRed q11EdgeS004G012082P04LogArgument = q11EdgeS004G012082P04LogK := by
  have hBridge1 : q11EdgeS004G012082P04LogArgument = N3.frac (75142183346939093964948301657008631033287641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (3777048351715914835580715968901605433497961 : Int) * 75142183346939093964948301657008631033287641 + (-9190900092677970765253571335939802112840020 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P04LogArgument.num = (75142183346939093964948301657008631033287641 : Int) ∧ q11EdgeS004G012082P04LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (3777048351715914835580715968901605433497961) (-9190900092677970765253571335939802112840020) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75142183346939093964948301657008631033287641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75142183346939093964948301657008631033287641 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75142183346939093964948301657008631033287641 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 30880072342533258745447043090881716025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (30880072342533258745447043090881716025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 30880072342533258745447043090881716025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (61760144685066517490894086181763432050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75142183346939093964948301657008631033287641 : Int) * 1 * (61760144685066517490894086181763432050000000 : Int) = (75142183346939093964948301657008631033287641 : Int) * 30880072342533258745447043090881716025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P04LogArgument / pow2z (1 : Int)) = N3.frac (75142183346939093964948301657008631033287641) (61760144685066517490894086181763432050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (61760144685066517490894086181763432050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61760144685066517490894086181763432049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (75142183346939093964948301657008631033287641 : Int) * 3 ≤ (4 : Int) * 61760144685066517490894086181763432050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21614028699448788068731439756027835100137077 rfl
  have hBridge42 : (q11EdgeS004G012082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (61760144685066517490894086181763432050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61760144685066517490894086181763432049999999 rfl
  have hInt45 : (2 : Int) * 61760144685066517490894086181763432050000000 ≤ (75142183346939093964948301657008631033287641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101906260670684246913056732607499028999862923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75142183346939093964948301657008631033287641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G012082P04LogDown_exact : rdn (q11EdgeS004G012082P04LogArgument / pow2z q11EdgeS004G012082P04LogK) = q11EdgeS004G012082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogArgument = N3.frac (75142183346939093964948301657008631033287641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61760144685066517490894086181763432050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75142183346939093964948301657008631033287641 : Int) * 1 * (61760144685066517490894086181763432050000000 : Int) = (75142183346939093964948301657008631033287641 : Int) * 30880072342533258745447043090881716025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P04LogArgument / pow2z q11EdgeS004G012082P04LogK) = N3.frac (75142183346939093964948301657008631033287641) (61760144685066517490894086181763432050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (61760144685066517490894086181763432050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1337751145949 : Int) * 61760144685066517490894086181763432050000000 ≤ (75142183346939093964948301657008631033287641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11867471796709080343040815780788731283116416 rfl
  have hInt18 : (75142183346939093964948301657008631033287641 : Int) * 1099511627776 < ((1337751145949 : Int)+1) * 61760144685066517490894086181763432050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49892672888357437147853270400974700766883583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P04LogArgument / pow2z q11EdgeS004G012082P04LogK)) = N3.frac (1337751145949) 1099511627776 := root129_rdn_cert (1337751145949 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P04LogDown = N3.frac (1337751145949) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1337751145949 : Int) * 1099511627776 = (1337751145949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P04LogArgument / pow2z q11EdgeS004G012082P04LogK)) = q11EdgeS004G012082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P04LogUp_exact : rup (q11EdgeS004G012082P04LogArgument / pow2z q11EdgeS004G012082P04LogK) = q11EdgeS004G012082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G012082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogArgument = N3.frac (75142183346939093964948301657008631033287641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61760144685066517490894086181763432050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75142183346939093964948301657008631033287641 : Int) * 1 * (61760144685066517490894086181763432050000000 : Int) = (75142183346939093964948301657008631033287641 : Int) * 30880072342533258745447043090881716025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P04LogArgument / pow2z q11EdgeS004G012082P04LogK) = N3.frac (75142183346939093964948301657008631033287641) (61760144685066517490894086181763432050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (61760144685066517490894086181763432050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1337751145950 : Int)-1) * 61760144685066517490894086181763432050000000 < (75142183346939093964948301657008631033287641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11867471796709080343040815780788731283116415 rfl
  have hInt18 : (75142183346939093964948301657008631033287641 : Int) * 1099511627776 ≤ (1337751145950 : Int) * 61760144685066517490894086181763432050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49892672888357437147853270400974700766883584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P04LogArgument / pow2z q11EdgeS004G012082P04LogK)) = N3.frac (1337751145950) 1099511627776 := root129_rup_cert (1337751145950 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P04LogUp = N3.frac (668875572975) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1337751145950 : Int) * 549755813888 = (668875572975 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P04LogArgument / pow2z q11EdgeS004G012082P04LogK)) = q11EdgeS004G012082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P04LogY_exact : logCoordinate q11EdgeS004G012082P04LogDown = q11EdgeS004G012082P04LogY := by
  have hBridge1 : q11EdgeS004G012082P04LogDown = N3.frac (1337751145949) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1337751145949 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (238239518173 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P04LogDown - (1 : Rat)) = N3.frac (238239518173) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1337751145949 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2437262773725 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P04LogDown + (1 : Rat)) = N3.frac (2437262773725) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (238239518173 : Int) * 1099511627776 * (2437262773725 : Int) = (238239518173 : Int) * 1099511627776 * (2437262773725 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P04LogDown - (1 : Rat)) / (q11EdgeS004G012082P04LogDown + (1 : Rat))) = N3.frac (238239518173) (2437262773725) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P04LogDown = ((q11EdgeS004G012082P04LogDown - (1 : Rat)) / (q11EdgeS004G012082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P04LogDown = N3.frac (238239518173) (2437262773725) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt23 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (238239518173 : Int) * 2437262773725 = (238239518173 : Int) * 2437262773725 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P04LogDown = q11EdgeS004G012082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P04LogH0 : Rat := ((63483480894467583505303914499760247136354274969150974692228027266719302259003435818313582980929337658129889338852837238125852 : Rat) / 63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125)
def q11EdgeS004G012082P04LogH1 : Rat := ((3571457449854887226554543581570280970755830224511540892288747177693822283041575939775619945682895863 : Rat) / 10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125)
def q11EdgeS004G012082P04LogH2 : Rat := ((361133958918544142970684435002761881718632416649968698311090458011043061472 : Rat) / 1793338809018612309057124561223229313503269556503216718363416411096923828125)
def q11EdgeS004G012082P04LogH3 : Rat := ((43451040546040734729325660778505770189633599628143 : Rat) / 301896193070780062446127168639511690669589083203125)
def q11EdgeS004G012082P04LogH4 : Rat := ((813007045953286602832756 : Rat) / 7260305345560276228236875)
def q11EdgeS004G012082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P04LogP1 : Rat := ((56758068019303197257929 : Rat) / 5940249828185680550375625)
def q11EdgeS004G012082P04LogP2 : Rat := ((3221478285283848365538508866722517664553369041 : Rat) / 35286568021260007298897980750072795013328594140625)
def q11EdgeS004G012082P04LogP3 : Rat := ((182844883638848895635892541439135167551494865957898646312710000376089 : Rat) / 209611029625552088071611961701416413266615922188687668380139580517822265625)
def q11EdgeS004G012082P04LogP4 : Rat := ((10377922342555363916710667185471982501779556073418504177988174023088489721972697743537259681 : Rat) / 1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625)
def q11EdgeS004G012082P04LogP5 : Rat := ((589030822217803721055225189422307455286681057318907048751779852452080220619298875808039624171507464755322009260649 : Rat) / 7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625)
def q11EdgeS004G012082P04LogP6 : Rat := ((33432251472904192562575876135222162942902697832092259518966349006457722673376430826966655361137127134570592565587832086201582521442935921 : Rat) / 43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625)
theorem q11EdgeS004G012082P04LogH6_exact : hsum (q11EdgeS004G012082P04LogY ^ 2) 6 0 = q11EdgeS004G012082P04LogH6 := by
  have hBridge1 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt2 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge6 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge8 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P04LogH5_exact : hsum (q11EdgeS004G012082P04LogY ^ 2) 5 1 = q11EdgeS004G012082P04LogH5 := by
  have hBridge1 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt2 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge6 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge8 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56758068019303197257929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5940249828185680550375625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH6)) = q11EdgeS004G012082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 5 0 q11EdgeS004G012082P04LogH6 q11EdgeS004G012082P04LogH5 q11EdgeS004G012082P04LogH6_exact hBridge32
theorem q11EdgeS004G012082P04LogH4_exact : hsum (q11EdgeS004G012082P04LogY ^ 2) 4 2 = q11EdgeS004G012082P04LogH4 := by
  have hBridge1 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt2 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge6 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge8 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogH4 = N3.frac (813007045953286602832756) (7260305345560276228236875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65342748110042486054131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56758068019303197257929 : Int) * (1 : Int) * (65342748110042486054131875 : Int) = (56758068019303197257929 : Int) * 5940249828185680550375625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH5) = N3.frac (56758068019303197257929) (65342748110042486054131875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65342748110042486054131875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7260305345560276228236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65342748110042486054131875 + (56758068019303197257929 : Int) * 9) * (7260305345560276228236875 : Int) = (813007045953286602832756 : Int) * 9 * 65342748110042486054131875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH5)) = N3.frac (813007045953286602832756) (7260305345560276228236875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7260305345560276228236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7260305345560276228236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (813007045953286602832756 : Int) * 7260305345560276228236875 = (813007045953286602832756 : Int) * 7260305345560276228236875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH5)) = q11EdgeS004G012082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 4 1 q11EdgeS004G012082P04LogH5 q11EdgeS004G012082P04LogH4 q11EdgeS004G012082P04LogH5_exact hBridge32
theorem q11EdgeS004G012082P04LogH3_exact : hsum (q11EdgeS004G012082P04LogY ^ 2) 3 3 = q11EdgeS004G012082P04LogH3 := by
  have hBridge1 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt2 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge6 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge8 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogH3 = N3.frac (43451040546040734729325660778505770189633599628143) (301896193070780062446127168639511690669589083203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P04LogH4 = N3.frac (813007045953286602832756) (7260305345560276228236875) := rfl
  have hInt19 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7260305345560276228236875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43128027581540008920875309805644527238512726171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56758068019303197257929 : Int) * (813007045953286602832756 : Int) * (43128027581540008920875309805644527238512726171875 : Int) = (46144709214389401207192996123034707302981922324 : Int) * 5940249828185680550375625 * 7260305345560276228236875 := rfl
  have hBridge23 : ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH4) = N3.frac (46144709214389401207192996123034707302981922324) (43128027581540008920875309805644527238512726171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43128027581540008920875309805644527238512726171875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (301896193070780062446127168639511690669589083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43128027581540008920875309805644527238512726171875 + (46144709214389401207192996123034707302981922324 : Int) * 7) * (301896193070780062446127168639511690669589083203125 : Int) = (43451040546040734729325660778505770189633599628143 : Int) * 7 * 43128027581540008920875309805644527238512726171875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH4)) = N3.frac (43451040546040734729325660778505770189633599628143) (301896193070780062446127168639511690669589083203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (301896193070780062446127168639511690669589083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (301896193070780062446127168639511690669589083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43451040546040734729325660778505770189633599628143 : Int) * 301896193070780062446127168639511690669589083203125 = (43451040546040734729325660778505770189633599628143 : Int) * 301896193070780062446127168639511690669589083203125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH4)) = q11EdgeS004G012082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 3 2 q11EdgeS004G012082P04LogH4 q11EdgeS004G012082P04LogH3 q11EdgeS004G012082P04LogH4_exact hBridge32
theorem q11EdgeS004G012082P04LogH2_exact : hsum (q11EdgeS004G012082P04LogY ^ 2) 2 4 = q11EdgeS004G012082P04LogH2 := by
  have hBridge1 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt2 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge6 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge8 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogH2 = N3.frac (361133958918544142970684435002761881718632416649968698311090458011043061472) (1793338809018612309057124561223229313503269556503216718363416411096923828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P04LogH3 = N3.frac (43451040546040734729325660778505770189633599628143) (301896193070780062446127168639511690669589083203125) := rfl
  have hInt19 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (301896193070780062446127168639511690669589083203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1793338809018612309057124561223229313503269556503216718363416411096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56758068019303197257929 : Int) * (43451040546040734729325660778505770189633599628143 : Int) * (1793338809018612309057124561223229313503269556503216718363416411096923828125 : Int) = (2466197114821681159259522758116019017978505349325354638407175791658295847 : Int) * 5940249828185680550375625 * 301896193070780062446127168639511690669589083203125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH3) = N3.frac (2466197114821681159259522758116019017978505349325354638407175791658295847) (1793338809018612309057124561223229313503269556503216718363416411096923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1793338809018612309057124561223229313503269556503216718363416411096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1793338809018612309057124561223229313503269556503216718363416411096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1793338809018612309057124561223229313503269556503216718363416411096923828125 + (2466197114821681159259522758116019017978505349325354638407175791658295847 : Int) * 5) * (1793338809018612309057124561223229313503269556503216718363416411096923828125 : Int) = (361133958918544142970684435002761881718632416649968698311090458011043061472 : Int) * 5 * 1793338809018612309057124561223229313503269556503216718363416411096923828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH3)) = N3.frac (361133958918544142970684435002761881718632416649968698311090458011043061472) (1793338809018612309057124561223229313503269556503216718363416411096923828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1793338809018612309057124561223229313503269556503216718363416411096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1793338809018612309057124561223229313503269556503216718363416411096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (361133958918544142970684435002761881718632416649968698311090458011043061472 : Int) * 1793338809018612309057124561223229313503269556503216718363416411096923828125 = (361133958918544142970684435002761881718632416649968698311090458011043061472 : Int) * 1793338809018612309057124561223229313503269556503216718363416411096923828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH3)) = q11EdgeS004G012082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 2 3 q11EdgeS004G012082P04LogH3 q11EdgeS004G012082P04LogH2 q11EdgeS004G012082P04LogH3_exact hBridge32
theorem q11EdgeS004G012082P04LogH1_exact : hsum (q11EdgeS004G012082P04LogY ^ 2) 1 5 = q11EdgeS004G012082P04LogH1 := by
  have hBridge1 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt2 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge6 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge8 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogH1 = N3.frac (3571457449854887226554543581570280970755830224511540892288747177693822283041575939775619945682895863) (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P04LogH2 = N3.frac (361133958918544142970684435002761881718632416649968698311090458011043061472) (1793338809018612309057124561223229313503269556503216718363416411096923828125) := rfl
  have hInt19 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1793338809018612309057124561223229313503269556503216718363416411096923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56758068019303197257929 : Int) * (361133958918544142970684435002761881718632416649968698311090458011043061472 : Int) * (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 : Int) = (20497265804378974973273314603288798196371769353956085075597923791384249616444599231407451786411488 : Int) * 5940249828185680550375625 * 1793338809018612309057124561223229313503269556503216718363416411096923828125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH2) = N3.frac (20497265804378974973273314603288798196371769353956085075597923791384249616444599231407451786411488) (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 + (20497265804378974973273314603288798196371769353956085075597923791384249616444599231407451786411488 : Int) * 3) * (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 : Int) = (3571457449854887226554543581570280970755830224511540892288747177693822283041575939775619945682895863 : Int) * 3 * 10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH2)) = N3.frac (3571457449854887226554543581570280970755830224511540892288747177693822283041575939775619945682895863) (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3571457449854887226554543581570280970755830224511540892288747177693822283041575939775619945682895863 : Int) * 10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 = (3571457449854887226554543581570280970755830224511540892288747177693822283041575939775619945682895863 : Int) * 10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH2)) = q11EdgeS004G012082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 1 4 q11EdgeS004G012082P04LogH2 q11EdgeS004G012082P04LogH1 q11EdgeS004G012082P04LogH2_exact hBridge32
theorem q11EdgeS004G012082P04LogH0_exact : hsum (q11EdgeS004G012082P04LogY ^ 2) 0 6 = q11EdgeS004G012082P04LogH0 := by
  have hBridge1 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt2 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge6 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge8 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P04LogH0 = N3.frac (63483480894467583505303914499760247136354274969150974692228027266719302259003435818313582980929337658129889338852837238125852) (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P04LogH1 = N3.frac (3571457449854887226554543581570280970755830224511540892288747177693822283041575939775619945682895863) (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125) := rfl
  have hInt19 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56758068019303197257929 : Int) * (3571457449854887226554543581570280970755830224511540892288747177693822283041575939775619945682895863 : Int) * (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 : Int) = (202709024866910826989963148442316747575388997653973334977686424541796746782151142024879728817805678008104799344017658047727 : Int) * 5940249828185680550375625 * 10652880552151524754743810800900976517678375365472754421639447761707314100275394021632637481689453125 := rfl
  have hBridge23 : ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH1) = N3.frac (202709024866910826989963148442316747575388997653973334977686424541796746782151142024879728817805678008104799344017658047727) (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 + (202709024866910826989963148442316747575388997653973334977686424541796746782151142024879728817805678008104799344017658047727 : Int) * 1) * (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 : Int) = (63483480894467583505303914499760247136354274969150974692228027266719302259003435818313582980929337658129889338852837238125852 : Int) * 1 * 63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH1)) = N3.frac (63483480894467583505303914499760247136354274969150974692228027266719302259003435818313582980929337658129889338852837238125852) (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63483480894467583505303914499760247136354274969150974692228027266719302259003435818313582980929337658129889338852837238125852 : Int) * 63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 = (63483480894467583505303914499760247136354274969150974692228027266719302259003435818313582980929337658129889338852837238125852 : Int) * 63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P04LogY ^ 2) * q11EdgeS004G012082P04LogH1)) = q11EdgeS004G012082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 0 5 q11EdgeS004G012082P04LogH1 q11EdgeS004G012082P04LogH0 q11EdgeS004G012082P04LogH1_exact hBridge32
theorem q11EdgeS004G012082P04LogP0_exact : (q11EdgeS004G012082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P04LogP0 := by
  have hBridge1 : q11EdgeS004G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P04LogP1_exact : (q11EdgeS004G012082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P04LogP1 := by
  have hBridge1 : q11EdgeS004G012082P04LogP1 = N3.frac (56758068019303197257929) (5940249828185680550375625) := rfl
  have hBridge2 : q11EdgeS004G012082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt4 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge8 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge10 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56758068019303197257929 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 1 * 5940249828185680550375625 := rfl
  have hBridge15 : (q11EdgeS004G012082P04LogP0 * (q11EdgeS004G012082P04LogY ^ 2)) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56758068019303197257929 : Int) * 5940249828185680550375625 = (56758068019303197257929 : Int) * 5940249828185680550375625 := rfl
  have hBridge19 : (q11EdgeS004G012082P04LogP0 * (q11EdgeS004G012082P04LogY ^ 2)) = q11EdgeS004G012082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 0 q11EdgeS004G012082P04LogP0 q11EdgeS004G012082P04LogP1 q11EdgeS004G012082P04LogP0_exact hBridge19
theorem q11EdgeS004G012082P04LogP2_exact : (q11EdgeS004G012082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P04LogP2 := by
  have hBridge1 : q11EdgeS004G012082P04LogP2 = N3.frac (3221478285283848365538508866722517664553369041) (35286568021260007298897980750072795013328594140625) := rfl
  have hBridge2 : q11EdgeS004G012082P04LogP1 = N3.frac (56758068019303197257929) (5940249828185680550375625) := rfl
  have hBridge3 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt4 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge8 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge10 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge9.trans hBridge8
  have hInt11 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35286568021260007298897980750072795013328594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56758068019303197257929 : Int) * (56758068019303197257929 : Int) * (35286568021260007298897980750072795013328594140625 : Int) = (3221478285283848365538508866722517664553369041 : Int) * 5940249828185680550375625 * 5940249828185680550375625 := rfl
  have hBridge15 : (q11EdgeS004G012082P04LogP1 * (q11EdgeS004G012082P04LogY ^ 2)) = N3.frac (3221478285283848365538508866722517664553369041) (35286568021260007298897980750072795013328594140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35286568021260007298897980750072795013328594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35286568021260007298897980750072795013328594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3221478285283848365538508866722517664553369041 : Int) * 35286568021260007298897980750072795013328594140625 = (3221478285283848365538508866722517664553369041 : Int) * 35286568021260007298897980750072795013328594140625 := rfl
  have hBridge19 : (q11EdgeS004G012082P04LogP1 * (q11EdgeS004G012082P04LogY ^ 2)) = q11EdgeS004G012082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 1 q11EdgeS004G012082P04LogP1 q11EdgeS004G012082P04LogP2 q11EdgeS004G012082P04LogP1_exact hBridge19
theorem q11EdgeS004G012082P04LogP3_exact : (q11EdgeS004G012082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P04LogP3 := by
  have hBridge1 : q11EdgeS004G012082P04LogP3 = N3.frac (182844883638848895635892541439135167551494865957898646312710000376089) (209611029625552088071611961701416413266615922188687668380139580517822265625) := rfl
  have hBridge2 : q11EdgeS004G012082P04LogP2 = N3.frac (3221478285283848365538508866722517664553369041) (35286568021260007298897980750072795013328594140625) := rfl
  have hBridge3 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt4 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge8 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge10 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge9.trans hBridge8
  have hInt11 : (35286568021260007298897980750072795013328594140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (209611029625552088071611961701416413266615922188687668380139580517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3221478285283848365538508866722517664553369041 : Int) * (56758068019303197257929 : Int) * (209611029625552088071611961701416413266615922188687668380139580517822265625 : Int) = (182844883638848895635892541439135167551494865957898646312710000376089 : Int) * 35286568021260007298897980750072795013328594140625 * 5940249828185680550375625 := rfl
  have hBridge15 : (q11EdgeS004G012082P04LogP2 * (q11EdgeS004G012082P04LogY ^ 2)) = N3.frac (182844883638848895635892541439135167551494865957898646312710000376089) (209611029625552088071611961701416413266615922188687668380139580517822265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (209611029625552088071611961701416413266615922188687668380139580517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (209611029625552088071611961701416413266615922188687668380139580517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (182844883638848895635892541439135167551494865957898646312710000376089 : Int) * 209611029625552088071611961701416413266615922188687668380139580517822265625 = (182844883638848895635892541439135167551494865957898646312710000376089 : Int) * 209611029625552088071611961701416413266615922188687668380139580517822265625 := rfl
  have hBridge19 : (q11EdgeS004G012082P04LogP2 * (q11EdgeS004G012082P04LogY ^ 2)) = q11EdgeS004G012082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 2 q11EdgeS004G012082P04LogP2 q11EdgeS004G012082P04LogP3 q11EdgeS004G012082P04LogP2_exact hBridge19
theorem q11EdgeS004G012082P04LogP4_exact : (q11EdgeS004G012082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P04LogP4 := by
  have hBridge1 : q11EdgeS004G012082P04LogP4 = N3.frac (10377922342555363916710667185471982501779556073418504177988174023088489721972697743537259681) (1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625) := rfl
  have hBridge2 : q11EdgeS004G012082P04LogP3 = N3.frac (182844883638848895635892541439135167551494865957898646312710000376089) (209611029625552088071611961701416413266615922188687668380139580517822265625) := rfl
  have hBridge3 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt4 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge8 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge10 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge9.trans hBridge8
  have hInt11 : (209611029625552088071611961701416413266615922188687668380139580517822265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (182844883638848895635892541439135167551494865957898646312710000376089 : Int) * (56758068019303197257929 : Int) * (1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625 : Int) = (10377922342555363916710667185471982501779556073418504177988174023088489721972697743537259681 : Int) * 209611029625552088071611961701416413266615922188687668380139580517822265625 * 5940249828185680550375625 := rfl
  have hBridge15 : (q11EdgeS004G012082P04LogP3 * (q11EdgeS004G012082P04LogY ^ 2)) = N3.frac (10377922342555363916710667185471982501779556073418504177988174023088489721972697743537259681) (1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10377922342555363916710667185471982501779556073418504177988174023088489721972697743537259681 : Int) * 1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625 = (10377922342555363916710667185471982501779556073418504177988174023088489721972697743537259681 : Int) * 1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625 := rfl
  have hBridge19 : (q11EdgeS004G012082P04LogP3 * (q11EdgeS004G012082P04LogY ^ 2)) = q11EdgeS004G012082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 3 q11EdgeS004G012082P04LogP3 q11EdgeS004G012082P04LogP4 q11EdgeS004G012082P04LogP3_exact hBridge19
theorem q11EdgeS004G012082P04LogP5_exact : (q11EdgeS004G012082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P04LogP5 := by
  have hBridge1 : q11EdgeS004G012082P04LogP5 = N3.frac (589030822217803721055225189422307455286681057318907048751779852452080220619298875808039624171507464755322009260649) (7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625) := rfl
  have hBridge2 : q11EdgeS004G012082P04LogP4 = N3.frac (10377922342555363916710667185471982501779556073418504177988174023088489721972697743537259681) (1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625) := rfl
  have hBridge3 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt4 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge8 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge10 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge9.trans hBridge8
  have hInt11 : (1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10377922342555363916710667185471982501779556073418504177988174023088489721972697743537259681 : Int) * (56758068019303197257929 : Int) * (7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625 : Int) = (589030822217803721055225189422307455286681057318907048751779852452080220619298875808039624171507464755322009260649 : Int) * 1245141882719009386918107755949464787780589328431880386944870517602153596136085015515503082275390625 * 5940249828185680550375625 := rfl
  have hBridge15 : (q11EdgeS004G012082P04LogP4 * (q11EdgeS004G012082P04LogY ^ 2)) = N3.frac (589030822217803721055225189422307455286681057318907048751779852452080220619298875808039624171507464755322009260649) (7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (589030822217803721055225189422307455286681057318907048751779852452080220619298875808039624171507464755322009260649 : Int) * 7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625 = (589030822217803721055225189422307455286681057318907048751779852452080220619298875808039624171507464755322009260649 : Int) * 7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625 := rfl
  have hBridge19 : (q11EdgeS004G012082P04LogP4 * (q11EdgeS004G012082P04LogY ^ 2)) = q11EdgeS004G012082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 4 q11EdgeS004G012082P04LogP4 q11EdgeS004G012082P04LogP5 q11EdgeS004G012082P04LogP4_exact hBridge19
theorem q11EdgeS004G012082P04LogP6_exact : (q11EdgeS004G012082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P04LogP6 := by
  have hBridge1 : q11EdgeS004G012082P04LogP6 = N3.frac (33432251472904192562575876135222162942902697832092259518966349006457722673376430826966655361137127134570592565587832086201582521442935921) (43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625) := rfl
  have hBridge2 : q11EdgeS004G012082P04LogP5 = N3.frac (589030822217803721055225189422307455286681057318907048751779852452080220619298875808039624171507464755322009260649) (7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625) := rfl
  have hBridge3 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hInt4 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge8 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge10 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge9.trans hBridge8
  have hInt11 : (7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (589030822217803721055225189422307455286681057318907048751779852452080220619298875808039624171507464755322009260649 : Int) * (56758068019303197257929 : Int) * (43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625 : Int) = (33432251472904192562575876135222162942902697832092259518966349006457722673376430826966655361137127134570592565587832086201582521442935921 : Int) * 7396453854888390313049682625478719136350778879785363795003286591942825319610280027098679600896153088585663127994537353515625 * 5940249828185680550375625 := rfl
  have hBridge15 : (q11EdgeS004G012082P04LogP5 * (q11EdgeS004G012082P04LogY ^ 2)) = N3.frac (33432251472904192562575876135222162942902697832092259518966349006457722673376430826966655361137127134570592565587832086201582521442935921) (43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33432251472904192562575876135222162942902697832092259518966349006457722673376430826966655361137127134570592565587832086201582521442935921 : Int) * 43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625 = (33432251472904192562575876135222162942902697832092259518966349006457722673376430826966655361137127134570592565587832086201582521442935921 : Int) * 43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625 := rfl
  have hBridge19 : (q11EdgeS004G012082P04LogP5 * (q11EdgeS004G012082P04LogY ^ 2)) = q11EdgeS004G012082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04LogY ^ 2) 5 q11EdgeS004G012082P04LogP5 q11EdgeS004G012082P04LogP6 q11EdgeS004G012082P04LogP5_exact hBridge19
def q11EdgeS004G012082P04LogPositive : QI := ⟨((977763836545 : Rat) / 1099511627776), ((977763836547 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082P04LogPositive_exact : logPos q11EdgeS004G012082P04LogArgument q11EdgeS004G012082P04LogK = q11EdgeS004G012082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P04LogArgument q11EdgeS004G012082P04LogK q11EdgeS004G012082P04LogDown q11EdgeS004G012082P04LogUp q11EdgeS004G012082P04LogY q11EdgeS004G012082P04LogH0 q11EdgeS004G012082P04LogP6 q11EdgeS004G012082P04LogPositive
    q11EdgeS004G012082P04LogDown_exact q11EdgeS004G012082P04LogUp_exact q11EdgeS004G012082P04LogY_exact q11EdgeS004G012082P04LogH0_exact q11EdgeS004G012082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P04LogDown = N3.frac (1337751145949) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P04LogUp = N3.frac (668875572975) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082P04LogY = N3.frac (238239518173) (2437262773725) := rfl
  have hBridge7 : q11EdgeS004G012082P04LogH0 = N3.frac (63483480894467583505303914499760247136354274969150974692228027266719302259003435818313582980929337658129889338852837238125852) (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125) := rfl
  have hBridge8 : q11EdgeS004G012082P04LogP6 = N3.frac (33432251472904192562575876135222162942902697832092259518966349006457722673376430826966655361137127134570592565587832086201582521442935921) (43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1337751145949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1337751145948 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2437262773725 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2437262773724 rfl
  have hInt15 : (0 : Int) * 2437262773725 ≤ (238239518173 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 238239518173 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G012082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (238239518173 : Int) * (63483480894467583505303914499760247136354274969150974692228027266719302259003435818313582980929337658129889338852837238125852 : Int) * (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 : Int) = (15124273900242808155671246980353669601784445500479282649569722183869512728623729000506557978797858451432889032338109472165095046015108396 : Int) * 2437262773725 * 63280771869600672678313951351317930388778885971497001357250340842177505512221284676288703252111531980121784539508819580078125 := rfl
  have hBridge21 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0) = N3.frac (15124273900242808155671246980353669601784445500479282649569722183869512728623729000506557978797858451432889032338109472165095046015108396) (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (15124273900242808155671246980353669601784445500479282649569722183869512728623729000506557978797858451432889032338109472165095046015108396 : Int) * (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 : Int) = (30248547800485616311342493960707339203568891000958565299139444367739025457247458001013115957595716902865778064676218944330190092030216792 : Int) * 1 * 154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) = N3.frac (30248547800485616311342493960707339203568891000958565299139444367739025457247458001013115957595716902865778064676218944330190092030216792) (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (107085487408375150101956697686718821288823449985226223243892699874740751725526714018137385425377296731958625587401498001581940889848827089737875759601593017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (238239518173 : Int) * (33432251472904192562575876135222162942902697832092259518966349006457722673376430826966655361137127134570592565587832086201582521442935921 : Int) * (107085487408375150101956697686718821288823449985226223243892699874740751725526714018137385425377296731958625587401498001581940889848827089737875759601593017578125 : Int) = (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333 : Int) * 2437262773725 * 43936783740684075138893832852638738625931642407039621451104391985348749072346689858002453180014791198079773882794894654781502406811773777008056640625 := rfl
  have hBridge31 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) = N3.frac (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333) (107085487408375150101956697686718821288823449985226223243892699874740751725526714018137385425377296731958625587401498001581940889848827089737875759601593017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2437262773725 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (238239518173 : Int) * (238239518173 : Int) * (5940249828185680550375625 : Int) = (56758068019303197257929 : Int) * 2437262773725 * 2437262773725 := rfl
  have hBridge36 : (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) = N3.frac (56758068019303197257929) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G012082P04LogY ^ 2) = (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogY) := pow_two q11EdgeS004G012082P04LogY
  have hBridge38 : (q11EdgeS004G012082P04LogY ^ 2) = N3.frac (56758068019303197257929) (5940249828185680550375625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5940249828185680550375625 - (56758068019303197257929 : Int) * 1) * (5940249828185680550375625 : Int) = (5883491760166377353117696 : Int) * 1 * 5940249828185680550375625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2)) = N3.frac (5883491760166377353117696) (5940249828185680550375625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (107085487408375150101956697686718821288823449985226223243892699874740751725526714018137385425377296731958625587401498001581940889848827089737875759601593017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5940249828185680550375625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (106062303947409304751363637099537519679209230512840980188895567181649896983951159910935982829570565626371616341438608987541929840330418421760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5883491760166377353117696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333 : Int) * 5940249828185680550375625 * (106062303947409304751363637099537519679209230512840980188895567181649896983951159910935982829570565626371616341438608987541929840330418421760000000000000000000000 : Int) = (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333 : Int) * 107085487408375150101956697686718821288823449985226223243892699874740751725526714018137385425377296731958625587401498001581940889848827089737875759601593017578125 * (5883491760166377353117696 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))) = N3.frac (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333) (106062303947409304751363637099537519679209230512840980188895567181649896983951159910935982829570565626371616341438608987541929840330418421760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (106062303947409304751363637099537519679209230512840980188895567181649896983951159910935982829570565626371616341438608987541929840330418421760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333 : Int) * (53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000 : Int) = (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333 : Int) * 1 * 106062303947409304751363637099537519679209230512840980188895567181649896983951159910935982829570565626371616341438608987541929840330418421760000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2)))) = N3.frac (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333) (53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G012082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G012082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G012082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((668875572975 : Int) * 1099511627776 - (1337751145949 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS004G012082P04LogUp - q11EdgeS004G012082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1337751145949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1337751145949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1337751145949 : Int) = (1 : Int) * 1099511627776 * (1337751145949 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G012082P04LogUp - q11EdgeS004G012082P04LogDown) / q11EdgeS004G012082P04LogDown) = N3.frac (1) (1337751145949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((30248547800485616311342493960707339203568891000958565299139444367739025457247458001013115957595716902865778064676218944330190092030216792 : Int) * 53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000 - (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333 : Int) * 154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625) * (4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 : Int) = (800851867834588347954377837714349941036234657688156151570638441203907498024090495786778288563974663805794355715816889722924279770310417506555785186154066214570903 : Int) * 154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 * 53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) = N3.frac (800851867834588347954377837714349941036234657688156151570638441203907498024090495786778288563974663805794355715816889722924279770310417506555785186154066214570903) (4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G012082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((800851867834588347954377837714349941036234657688156151570638441203907498024090495786778288563974663805794355715816889722924279770310417506555785186154066214570903 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000) * (4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 : Int) = (3631248165210878971530369767117796328317759313994523058729554364280827466641769683294481135232003263642325753986988141194492350087662145305328258327499046434556823 : Int) * 4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) + ((q11EdgeS004G012082P04LogK : Rat) * L2.lo)) = N3.frac (3631248165210878971530369767117796328317759313994523058729554364280827466641769683294481135232003263642325753986988141194492350087662145305328258327499046434556823) (4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((30248547800485616311342493960707339203568891000958565299139444367739025457247458001013115957595716902865778064676218944330190092030216792 : Int) * 53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000 + (7964883482343264401099686882208657493828034441539471564281415742299445115200058335270999908374656477921542104080741016728294421658663494533553992333 : Int) * 154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625) * (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Int) = (160170373567162988002131740086423858563218958188441133774927103964961367209680922066903819509521279558336810562683361441390542777377314969498243872862446705878037 : Int) * 154231869570361889500073285726877850953681695238606272818492055360207199553517925176114243627124780396930662150060087458841800689697265625 * 53031151973704652375681818549768759839604615256420490094447783590824948491975579955467991414785282813185808170719304493770964920165209210880000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) = N3.frac (160170373567162988002131740086423858563218958188441133774927103964961367209680922066903819509521279558336810562683361441390542777377314969498243872862446705878037) (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1337751145949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((160170373567162988002131740086423858563218958188441133774927103964961367209680922066903819509521279558336810562683361441390542777377314969498243872862446705878037 : Int) * 1337751145949 + (1 : Int) * 816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000) * (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Int) = (160170373567773475044410219648826492799758026156164185563890214439240575565139093233295622145136580314882806968734586205235887860834403227546243872862446705878037 : Int) * 816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 * 1337751145949 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) + ((q11EdgeS004G012082P04LogUp - q11EdgeS004G012082P04LogDown) / q11EdgeS004G012082P04LogDown)) = N3.frac (160170373567773475044410219648826492799758026156164185563890214439240575565139093233295622145136580314882806968734586205235887860834403227546243872862446705878037) (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G012082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((160170373567773475044410219648826492799758026156164185563890214439240575565139093233295622145136580314882806968734586205235887860834403227546243872862446705878037 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000) * (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Int) = (726249633043031599760425285269910821902648457423104005897203310129573444836129426602134895685518724213503293690756529854872563370133826076504811360901986971722773 : Int) * 816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) + ((q11EdgeS004G012082P04LogUp - q11EdgeS004G012082P04LogDown) / q11EdgeS004G012082P04LogDown)) + ((q11EdgeS004G012082P04LogK : Rat) * L2.hi)) = N3.frac (726249633043031599760425285269910821902648457423104005897203310129573444836129426602134895685518724213503293690756529854872563370133826076504811360901986971722773) (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (977763836545 : Int) * 4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 ≤ (3631248165210878971530369767117796328317759313994523058729554364280827466641769683294481135232003263642325753986988141194492350087662145305328258327499046434556823 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3425352796795949925183581348089053525615169988273325535356325811266274066749615033014588633315782473613360000850860806079527997777451657740303848347381513897115648 rfl
  have hInt114 : (3631248165210878971530369767117796328317759313994523058729554364280827466641769683294481135232003263642325753986988141194492350087662145305328258327499046434556823 : Int) * 1099511627776 < ((977763836545 : Int)+1) * 4083398701975258232927500028332194507649555374744377737272479336493521033882119656571035338938466776615307229145386446020364298852721109237760000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658045905179308307743918680243140982034385386471052201916153525227246967132504623556446705622684303001947228294525639940836301075269451497456151652618486102884351 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) + ((q11EdgeS004G012082P04LogK : Rat) * L2.lo))) = N3.frac (977763836545) 1099511627776 := root129_rdn_cert (977763836545 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((977763836547 : Int)-1) * 816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 < (726249633043031599760425285269910821902648457423104005897203310129573444836129426602134895685518724213503293690756529854872563370133826076504811360901986971722773 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 809358867137550479026763391151277210545009786786351280299921216170453074819765475952504146447681261524742850300207097976375896322084789885769498871651024238542847 rfl
  have hInt118 : (726249633043031599760425285269910821902648457423104005897203310129573444836129426602134895685518724213503293690756529854872563370133826076504811360901986971722773 : Int) * 1099511627776 ≤ (977763836547 : Int) * 816679740395051646585500005666438901529911074948875547454495867298704206776423931314207067787693355323061445829077289204072859770544221847552000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7320873257501167558736614515161690984901288162524267154574651128251131956658455361702921340012093798318595528870191227696963448459431961782501128348975761457152 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) + ((q11EdgeS004G012082P04LogUp - q11EdgeS004G012082P04LogDown) / q11EdgeS004G012082P04LogDown)) + ((q11EdgeS004G012082P04LogK : Rat) * L2.hi))) = N3.frac (977763836547) 1099511627776 := root129_rup_cert (977763836547 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G012082P04LogPositive.lo = N3.frac (977763836545) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G012082P04LogPositive.hi = N3.frac (977763836547) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (977763836545 : Int) * 1099511627776 = (977763836545 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) + ((q11EdgeS004G012082P04LogK : Rat) * L2.lo))) = q11EdgeS004G012082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (977763836547 : Int) * 1099511627776 = (977763836547 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G012082P04LogY * q11EdgeS004G012082P04LogP6) / ((1 : Rat) - (q11EdgeS004G012082P04LogY ^ 2))))) + ((q11EdgeS004G012082P04LogUp - q11EdgeS004G012082P04LogDown) / q11EdgeS004G012082P04LogDown)) + ((q11EdgeS004G012082P04LogK : Rat) * L2.hi))) = q11EdgeS004G012082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G012082P04LogValue : QI := ⟨((977763836545 : Rat) / 1099511627776), ((977763836547 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G012082P04LogValue_exact : logI q11EdgeS004G012082P04LogArgument = q11EdgeS004G012082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P04LogArgument q11EdgeS004G012082P04LogK q11EdgeS004G012082P04LogPositive q11EdgeS004G012082P04LogValue q11EdgeS004G012082P04LogK_exact q11EdgeS004G012082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P04LogArgument = N3.frac (75142183346939093964948301657008631033287641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (75142183346939093964948301657008631033287641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75142183346939093964948301657008631033287640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P04LogPositive.lo = N3.frac (977763836545) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G012082P04LogPositive.hi = N3.frac (977763836547) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G012082P04LogValue.lo = N3.frac (977763836545) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G012082P04LogValue.hi = N3.frac (977763836547) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (977763836545 : Int) * 1099511627776 = (977763836545 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G012082P04LogPositive.lo = q11EdgeS004G012082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (977763836547 : Int) * 1099511627776 = (977763836547 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G012082P04LogPositive.hi = q11EdgeS004G012082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P04AtanMagnitude : Rat := ((7780602908734838825371 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082P04AtanReduced : Rat := ((3821570583350000000000 : Rat) / 7780602908734838825371)
def q11EdgeS004G012082P04AtanRatio : Rat := ((-137461742034838825371 : Rat) / 19382776400819677650742)
def q11EdgeS004G012082P04AtanDown : Rat := ((-3898842473 : Rat) / 549755813888)
def q11EdgeS004G012082P04AtanUp : Rat := ((-7797684945 : Rat) / 1099511627776)
def q11EdgeS004G012082P04AtanIndex : Nat := 2
theorem q11EdgeS004G012082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P04AtanArgument = q11EdgeS004G012082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P04AtanArgument = N3.frac (7780602908734838825371) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (7780602908734838825371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7780602908734838825371 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P04AtanMagnitude = N3.frac (7780602908734838825371) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7780602908734838825371 : Int) * 3821570583350000000000 = (7780602908734838825371 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082P04AtanArgument = q11EdgeS004G012082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P04AtanMagnitude = q11EdgeS004G012082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P04AtanMagnitude = N3.frac (7780602908734838825371) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (7780602908734838825371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3959032325384838825370 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (7780602908734838825371 : Int) = (3821570583350000000000 : Int) * 1 * (7780602908734838825371 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P04AtanMagnitude) = N3.frac (3821570583350000000000) (7780602908734838825371) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P04AtanReduced = N3.frac (3821570583350000000000) (7780602908734838825371) := rfl
  have hInt14 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 7780602908734838825371 = (3821570583350000000000 : Int) * 7780602908734838825371 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P04AtanMagnitude) = q11EdgeS004G012082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P04AtanIndex_exact : atIdx q11EdgeS004G012082P04AtanReduced = q11EdgeS004G012082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P04AtanReduced = N3.frac (3821570583350000000000) (7780602908734838825371) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (7780602908734838825371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7780602908734838825370 rfl
  have hInt12 : (1 : Int) * 7780602908734838825371 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22791961758065161174629 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (7780602908734838825371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7780602908734838825370 rfl
  have hInt24 : (3 : Int) * 7780602908734838825371 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7230755940595483523887 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (7780602908734838825371 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7780602908734838825370 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3821570583350000000000 : Int) * 8 < (5 : Int) * 7780602908734838825371 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8330449876874194126854 rfl
  have hBridge37 : q11EdgeS004G012082P04AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G012082P04AtanIndex]
theorem q11EdgeS004G012082P04AtanRatio_exact : (q11EdgeS004G012082P04AtanReduced - (q11EdgeS004G012082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P04AtanReduced * ((q11EdgeS004G012082P04AtanIndex : Rat) / 4)) = q11EdgeS004G012082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P04AtanReduced = N3.frac (3821570583350000000000) (7780602908734838825371) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G012082P04AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G012082P04AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15561205817469677650742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 2 - (1 : Int) * 7780602908734838825371) * (15561205817469677650742 : Int) = (-137461742034838825371 : Int) * 7780602908734838825371 * 2 := rfl
  have hBridge16 : (q11EdgeS004G012082P04AtanReduced - ((q11EdgeS004G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-137461742034838825371) (15561205817469677650742) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (1 : Int) * (7780602908734838825371 : Int) = (1910785291675000000000 : Int) * 7780602908734838825371 * 2 := rfl
  have hBridge22 : (q11EdgeS004G012082P04AtanReduced * ((q11EdgeS004G012082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1910785291675000000000) (7780602908734838825371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 7780602908734838825371 + (1910785291675000000000 : Int) * 1) * (7780602908734838825371 : Int) = (9691388200409838825371 : Int) * 1 * 7780602908734838825371 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P04AtanReduced * ((q11EdgeS004G012082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (9691388200409838825371) (7780602908734838825371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (15561205817469677650742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7780602908734838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19382776400819677650742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9691388200409838825371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-137461742034838825371 : Int) * 7780602908734838825371 * (19382776400819677650742 : Int) = (-137461742034838825371 : Int) * 15561205817469677650742 * (9691388200409838825371 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P04AtanReduced - ((q11EdgeS004G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P04AtanReduced * ((q11EdgeS004G012082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-137461742034838825371) (19382776400819677650742) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P04AtanRatio = N3.frac (-137461742034838825371) (19382776400819677650742) := rfl
  have hInt35 : (19382776400819677650742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19382776400819677650742 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-137461742034838825371 : Int) * 19382776400819677650742 = (-137461742034838825371 : Int) * 19382776400819677650742 := rfl
  have hBridge38 : ((q11EdgeS004G012082P04AtanReduced - ((q11EdgeS004G012082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P04AtanReduced * ((q11EdgeS004G012082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P04AtanDown_exact : rdn q11EdgeS004G012082P04AtanRatio = q11EdgeS004G012082P04AtanDown := by
  have hBridge1 : q11EdgeS004G012082P04AtanRatio = N3.frac (-137461742034838825371) (19382776400819677650742) := rfl
  have hInt2 : 0 < (19382776400819677650742 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-7797684946 : Int) * 19382776400819677650742 ≤ (-137461742034838825371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10705423092291522025036 rfl
  have hInt4 : (-137461742034838825371 : Int) * 1099511627776 < ((-7797684946 : Int)+1) * 19382776400819677650742 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8677353308528155625705 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P04AtanRatio) = N3.frac (-7797684946) 1099511627776 := root129_rdn_cert (-7797684946 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-7797684946 : Int) * 549755813888 = (-3898842473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P04AtanRatio) = q11EdgeS004G012082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P04AtanUp_exact : rup q11EdgeS004G012082P04AtanRatio = q11EdgeS004G012082P04AtanUp := by
  have hBridge1 : q11EdgeS004G012082P04AtanRatio = N3.frac (-137461742034838825371) (19382776400819677650742) := rfl
  have hInt2 : 0 < (19382776400819677650742 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-7797684945 : Int)-1) * 19382776400819677650742 < (-137461742034838825371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10705423092291522025035 rfl
  have hInt4 : (-137461742034838825371 : Int) * 1099511627776 ≤ (-7797684945 : Int) * 19382776400819677650742 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8677353308528155625706 rfl
  have hBridge5 : (rup q11EdgeS004G012082P04AtanRatio) = N3.frac (-7797684945) 1099511627776 := root129_rup_cert (-7797684945 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P04AtanUp = N3.frac (-7797684945) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-7797684945 : Int) * 1099511627776 = (-7797684945 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P04AtanRatio) = q11EdgeS004G012082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P04AtanH0 : Rat := ((8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G012082P04AtanH1 : Rat := ((9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G012082P04AtanH2 : Rat := ((19130953585066797315540960780773297757480270309212009338448481134190157237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G012082P04AtanH3 : Rat := ((9042687641212670163762617094668329022259097976095 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G012082P04AtanH4 : Rat := ((3324409195186566811640423 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G012082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P04AtanP1 : Rat := ((15200972629268755729 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G012082P04AtanP2 : Rat := ((231069568875777868601904112723870321441 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G012082P04AtanP3 : Rat := ((3512482191937630952134428306316254341773274782329340285489 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G012082P04AtanP4 : Rat := ((53393145660437852290592369741950062452560221530056926160187573047096664316481 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G012082P04AtanP5 : Rat := ((811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G012082P04AtanP6 : Rat := ((12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G012082P04AtanH6_exact : hsum (-q11EdgeS004G012082P04AtanDown ^ 2) 6 0 = q11EdgeS004G012082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge8 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (-15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P04AtanH5_exact : hsum (-q11EdgeS004G012082P04AtanDown ^ 2) 5 1 = q11EdgeS004G012082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge8 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (-15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15200972629268755729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH6)) = q11EdgeS004G012082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P04AtanDown ^ 2) 5 0 q11EdgeS004G012082P04AtanH6 q11EdgeS004G012082P04AtanH5 q11EdgeS004G012082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e30447b8662046a1 : q11EdgeS004G012082P04AtanH4 = N3.frac (3324409195186566811640423) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanH4_exact : hsum (-q11EdgeS004G012082P04AtanDown ^ 2) 4 2 = q11EdgeS004G012082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge8 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (-15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P04AtanH4 = N3.frac (3324409195186566811640423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e30447b8662046a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15200972629268755729 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-15200972629268755729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH5) = N3.frac (-15200972629268755729) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-15200972629268755729 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324409195186566811640423 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH5)) = N3.frac (3324409195186566811640423) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324409195186566811640423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324409195186566811640423 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH5)) = q11EdgeS004G012082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P04AtanDown ^ 2) 4 1 q11EdgeS004G012082P04AtanH5 q11EdgeS004G012082P04AtanH4 q11EdgeS004G012082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_49ca27aecea9328b : q11EdgeS004G012082P04AtanH3 = N3.frac (9042687641212670163762617094668329022259097976095) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanH3_exact : hsum (-q11EdgeS004G012082P04AtanDown ^ 2) 3 3 = q11EdgeS004G012082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge8 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (-15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P04AtanH3 = N3.frac (9042687641212670163762617094668329022259097976095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49ca27aecea9328b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P04AtanH4 = N3.frac (3324409195186566811640423) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e30447b8662046a1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15200972629268755729 : Int) * (3324409195186566811640423 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-50534253184520374668972537667451694569233367 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH4) = N3.frac (-50534253184520374668972537667451694569233367) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-50534253184520374668972537667451694569233367 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9042687641212670163762617094668329022259097976095 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH4)) = N3.frac (9042687641212670163762617094668329022259097976095) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9042687641212670163762617094668329022259097976095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9042687641212670163762617094668329022259097976095 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH4)) = q11EdgeS004G012082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P04AtanDown ^ 2) 3 2 q11EdgeS004G012082P04AtanH4 q11EdgeS004G012082P04AtanH3 q11EdgeS004G012082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c3abd89e2a92743f : q11EdgeS004G012082P04AtanH2 = N3.frac (19130953585066797315540960780773297757480270309212009338448481134190157237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanH2_exact : hsum (-q11EdgeS004G012082P04AtanDown ^ 2) 2 4 = q11EdgeS004G012082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge8 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (-15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P04AtanH2 = N3.frac (19130953585066797315540960780773297757480270309212009338448481134190157237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c3abd89e2a92743f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P04AtanH3 = N3.frac (9042687641212670163762617094668329022259097976095) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_49ca27aecea9328b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15200972629268755729 : Int) * (9042687641212670163762617094668329022259097976095 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-137457647329100645636493891723359342840752328860438492407202836298255 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH3) = N3.frac (-137457647329100645636493891723359342840752328860438492407202836298255) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-137457647329100645636493891723359342840752328860438492407202836298255 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19130953585066797315540960780773297757480270309212009338448481134190157237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH3)) = N3.frac (19130953585066797315540960780773297757480270309212009338448481134190157237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19130953585066797315540960780773297757480270309212009338448481134190157237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19130953585066797315540960780773297757480270309212009338448481134190157237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH3)) = q11EdgeS004G012082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P04AtanDown ^ 2) 2 3 q11EdgeS004G012082P04AtanH3 q11EdgeS004G012082P04AtanH2 q11EdgeS004G012082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_53ed6ae4a2144142 : q11EdgeS004G012082P04AtanH1 = N3.frac (9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanH1_exact : hsum (-q11EdgeS004G012082P04AtanDown ^ 2) 1 5 = q11EdgeS004G012082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge8 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (-15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P04AtanH1 = N3.frac (9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_53ed6ae4a2144142
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P04AtanH2 = N3.frac (19130953585066797315540960780773297757480270309212009338448481134190157237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c3abd89e2a92743f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15200972629268755729 : Int) * (19130953585066797315540960780773297757480270309212009338448481134190157237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-290809101818411362507448611783130822609521805800398795761917088032756985517005288605854560773 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH2) = N3.frac (-290809101818411362507448611783130822609521805800398795761917088032756985517005288605854560773) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-290809101818411362507448611783130822609521805800398795761917088032756985517005288605854560773 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH2)) = N3.frac (9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH2)) = q11EdgeS004G012082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P04AtanDown ^ 2) 1 4 q11EdgeS004G012082P04AtanH2 q11EdgeS004G012082P04AtanH1 q11EdgeS004G012082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_155c0861fdd3c0bc : q11EdgeS004G012082P04AtanH0 = N3.frac (8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanH0_exact : hsum (-q11EdgeS004G012082P04AtanDown ^ 2) 0 6 = q11EdgeS004G012082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge8 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (-15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P04AtanH0 = N3.frac (8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_155c0861fdd3c0bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P04AtanH1 = N3.frac (9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_53ed6ae4a2144142
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15200972629268755729 : Int) * (9636681950619475124443156889770375823732561272420504090613742211953622646438857351260305123610107 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-146486938568334884443786675786419339340573602515240715265608571346589312811503283287077921199550670547019572418553003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH1) = N3.frac (-146486938568334884443786675786419339340573602515240715265608571346589312811503283287077921199550670547019572418553003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-146486938568334884443786675786419339340573602515240715265608571346589312811503283287077921199550670547019572418553003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH1)) = N3.frac (8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P04AtanDown ^ 2)) * q11EdgeS004G012082P04AtanH1)) = q11EdgeS004G012082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P04AtanDown ^ 2) 0 5 q11EdgeS004G012082P04AtanH1 q11EdgeS004G012082P04AtanH0 q11EdgeS004G012082P04AtanH1_exact hBridge33
theorem q11EdgeS004G012082P04AtanP0_exact : (q11EdgeS004G012082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f503660c1f2aadee : q11EdgeS004G012082P04AtanP1 = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanP1_exact : (q11EdgeS004G012082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P04AtanP1 = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f503660c1f2aadee
  have hBridge2 : q11EdgeS004G012082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge10 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15200972629268755729 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P04AtanP0 * (q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15200972629268755729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (15200972629268755729 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P04AtanP0 * (q11EdgeS004G012082P04AtanDown ^ 2)) = q11EdgeS004G012082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04AtanDown ^ 2) 0 q11EdgeS004G012082P04AtanP0 q11EdgeS004G012082P04AtanP1 q11EdgeS004G012082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5e888a3e127bb476 : q11EdgeS004G012082P04AtanP2 = N3.frac (231069568875777868601904112723870321441) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanP2_exact : (q11EdgeS004G012082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P04AtanP2 = N3.frac (231069568875777868601904112723870321441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e888a3e127bb476
  have hBridge2 : q11EdgeS004G012082P04AtanP1 = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f503660c1f2aadee
  have hBridge3 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge10 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15200972629268755729 : Int) * (15200972629268755729 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (231069568875777868601904112723870321441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P04AtanP1 * (q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (231069568875777868601904112723870321441) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (231069568875777868601904112723870321441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (231069568875777868601904112723870321441 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P04AtanP1 * (q11EdgeS004G012082P04AtanDown ^ 2)) = q11EdgeS004G012082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04AtanDown ^ 2) 1 q11EdgeS004G012082P04AtanP1 q11EdgeS004G012082P04AtanP2 q11EdgeS004G012082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d0c77f8bd1c0af32 : q11EdgeS004G012082P04AtanP3 = N3.frac (3512482191937630952134428306316254341773274782329340285489) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanP3_exact : (q11EdgeS004G012082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P04AtanP3 = N3.frac (3512482191937630952134428306316254341773274782329340285489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d0c77f8bd1c0af32
  have hBridge2 : q11EdgeS004G012082P04AtanP2 = N3.frac (231069568875777868601904112723870321441) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5e888a3e127bb476
  have hBridge3 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge10 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (231069568875777868601904112723870321441 : Int) * (15200972629268755729 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3512482191937630952134428306316254341773274782329340285489 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P04AtanP2 * (q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (3512482191937630952134428306316254341773274782329340285489) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3512482191937630952134428306316254341773274782329340285489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3512482191937630952134428306316254341773274782329340285489 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P04AtanP2 * (q11EdgeS004G012082P04AtanDown ^ 2)) = q11EdgeS004G012082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04AtanDown ^ 2) 2 q11EdgeS004G012082P04AtanP2 q11EdgeS004G012082P04AtanP3 q11EdgeS004G012082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0fc3ceeeb8593ae0 : q11EdgeS004G012082P04AtanP4 = N3.frac (53393145660437852290592369741950062452560221530056926160187573047096664316481) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanP4_exact : (q11EdgeS004G012082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P04AtanP4 = N3.frac (53393145660437852290592369741950062452560221530056926160187573047096664316481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fc3ceeeb8593ae0
  have hBridge2 : q11EdgeS004G012082P04AtanP3 = N3.frac (3512482191937630952134428306316254341773274782329340285489) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d0c77f8bd1c0af32
  have hBridge3 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge10 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3512482191937630952134428306316254341773274782329340285489 : Int) * (15200972629268755729 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (53393145660437852290592369741950062452560221530056926160187573047096664316481 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P04AtanP3 * (q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (53393145660437852290592369741950062452560221530056926160187573047096664316481) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53393145660437852290592369741950062452560221530056926160187573047096664316481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (53393145660437852290592369741950062452560221530056926160187573047096664316481 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P04AtanP3 * (q11EdgeS004G012082P04AtanDown ^ 2)) = q11EdgeS004G012082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04AtanDown ^ 2) 3 q11EdgeS004G012082P04AtanP3 q11EdgeS004G012082P04AtanP4 q11EdgeS004G012082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b0922a1612e53655 : q11EdgeS004G012082P04AtanP5 = N3.frac (811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanP5_exact : (q11EdgeS004G012082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P04AtanP5 = N3.frac (811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b0922a1612e53655
  have hBridge2 : q11EdgeS004G012082P04AtanP4 = N3.frac (53393145660437852290592369741950062452560221530056926160187573047096664316481) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0fc3ceeeb8593ae0
  have hBridge3 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge10 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53393145660437852290592369741950062452560221530056926160187573047096664316481 : Int) * (15200972629268755729 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P04AtanP4 * (q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P04AtanP4 * (q11EdgeS004G012082P04AtanDown ^ 2)) = q11EdgeS004G012082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04AtanDown ^ 2) 4 q11EdgeS004G012082P04AtanP4 q11EdgeS004G012082P04AtanP5 q11EdgeS004G012082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5406e0811bfeb170 : q11EdgeS004G012082P04AtanP6 = N3.frac (12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanP6_exact : (q11EdgeS004G012082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P04AtanP6 = N3.frac (12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5406e0811bfeb170
  have hBridge2 : q11EdgeS004G012082P04AtanP5 = N3.frac (811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_b0922a1612e53655
  have hBridge3 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-3898842473 : Int) * (-3898842473 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (15200972629268755729 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P04AtanDown ^ 2) = (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanDown) := pow_two q11EdgeS004G012082P04AtanDown
  have hBridge10 : (q11EdgeS004G012082P04AtanDown ^ 2) = N3.frac (15200972629268755729) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (811627745774875634610413728095183164598043869368605185626597311996534904163041889950393137869649 : Int) * (15200972629268755729 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P04AtanP5 * (q11EdgeS004G012082P04AtanDown ^ 2)) = N3.frac (12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P04AtanP5 * (q11EdgeS004G012082P04AtanDown ^ 2)) = q11EdgeS004G012082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P04AtanDown ^ 2) 5 q11EdgeS004G012082P04AtanP5 q11EdgeS004G012082P04AtanP6 q11EdgeS004G012082P04AtanP5_exact hBridge19
def q11EdgeS004G012082P04AtanSeries : QI := ⟨((-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137 : Rat) / (45045 * 2 ^ 507)), ((-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G012082P04AtanShifted : QI := ⟨((821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839 : Rat) / (4295825958251953125 * 2 ^ 507)), ((164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS004G012082P04AtanPositive : QI := ⟨((401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603 : Rat) / (859165191650390625 * 2 ^ 507)), ((2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G012082P04AtanValue : QI := ⟨((612560221555 : Rat) / 549755813888), ((153140055389 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_6890f2a882ca94e7 : q11EdgeS004G012082P04AtanSeries.lo = N3.frac (-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2b85079a293c3d40 : q11EdgeS004G012082P04AtanSeries.hi = N3.frac (-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanSeries_exact : atser q11EdgeS004G012082P04AtanRatio = q11EdgeS004G012082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P04AtanRatio q11EdgeS004G012082P04AtanDown q11EdgeS004G012082P04AtanUp q11EdgeS004G012082P04AtanH0 q11EdgeS004G012082P04AtanP6 q11EdgeS004G012082P04AtanSeries
    q11EdgeS004G012082P04AtanDown_exact q11EdgeS004G012082P04AtanUp_exact q11EdgeS004G012082P04AtanH0_exact q11EdgeS004G012082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P04AtanDown = N3.frac (-3898842473) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G012082P04AtanUp = N3.frac (-7797684945) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G012082P04AtanH0 = N3.frac (8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_155c0861fdd3c0bc
  have hBridge7 : q11EdgeS004G012082P04AtanP6 = N3.frac (12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5406e0811bfeb170
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-3898842473 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3898842472 rfl
  have hBridge11 : q11EdgeS004G012082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-3898842473 : Int) * (8737642407173871375230556145932061378075142407015902212368947936754184670734409921903940606762079341834730803558020963157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-34066691330975449613587812469171107073282276201997052731998720162142932954744837506111696663713385943741134203433431650980879767261 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanH0) = N3.frac (-34066691330975449613587812469171107073282276201997052731998720162142932954744837506111696663713385943741134203433431650980879767261) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G012082P04AtanDown) = N3.frac (3898842473) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-3898842473) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (3898842473 : Int) * (12337531148678984524084257530204786964282295378003493210703510210440556903400607106158639714537113500441976023969121 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (48102090454430102705009394689432503804260547181691609272257983818654811296751645119476924394941893650344880394298474995276233 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G012082P04AtanDown) * q11EdgeS004G012082P04AtanP6) = N3.frac (48102090454430102705009394689432503804260547181691609272257983818654811296751645119476924394941893650344880394298474995276233) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (48102090454430102705009394689432503804260547181691609272257983818654811296751645119476924394941893650344880394298474995276233 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (48102090454430102705009394689432503804260547181691609272257983818654811296751645119476924394941893650344880394298474995276233 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G012082P04AtanDown) * q11EdgeS004G012082P04AtanP6) / (13 : Rat)) = N3.frac (48102090454430102705009394689432503804260547181691609272257983818654811296751645119476924394941893650344880394298474995276233) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-34066691330975449613587812469171107073282276201997052731998720162142932954744837506111696663713385943741134203433431650980879767261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (48102090454430102705009394689432503804260547181691609272257983818654811296751645119476924394941893650344880394298474995276233 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanH0) - (((-q11EdgeS004G012082P04AtanDown) * q11EdgeS004G012082P04AtanP6) / (13 : Rat))) = N3.frac (-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-34066691330975449613587812469171107073282276201997052731998720162142932954744837506111696663713385943741134203433431650980879767261 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (48102090454430102705009394689432503804260547181691609272257983818654811296751645119476924394941893650344880394298474995276233 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-133848333901288753079863922255655608649274424103989671180604373863445126792171501654128939059039228016817755036607832782946756788311559036773581015920590447 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanH0) + (((-q11EdgeS004G012082P04AtanDown) * q11EdgeS004G012082P04AtanP6) / (13 : Rat))) = N3.frac (-133848333901288753079863922255655608649274424103989671180604373863445126792171501654128939059039228016817755036607832782946756788311559036773581015920590447) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7797684945 : Int) * 549755813888 - (-3898842473 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G012082P04AtanUp - q11EdgeS004G012082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-133848333901288753079863922255655608649274424103989671180604373863445126792171501654128939059039228016817755036607832782946756788311559036773581015920590447 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanH0) + (((-q11EdgeS004G012082P04AtanDown) * q11EdgeS004G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P04AtanUp - q11EdgeS004G012082P04AtanDown)) = N3.frac (-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G012082P04AtanSeries.lo = N3.frac (-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6890f2a882ca94e7
  have hBridge53 : q11EdgeS004G012082P04AtanSeries.hi = N3.frac (-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b85079a293c3d40
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanH0) - (((-q11EdgeS004G012082P04AtanDown) * q11EdgeS004G012082P04AtanP6) / (13 : Rat))) = q11EdgeS004G012082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G012082P04AtanDown * q11EdgeS004G012082P04AtanH0) + (((-q11EdgeS004G012082P04AtanDown) * q11EdgeS004G012082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P04AtanUp - q11EdgeS004G012082P04AtanDown)) = q11EdgeS004G012082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b4586f8fd58b0ad7 : q11EdgeS004G012082P04AtanShifted.lo = N3.frac (821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1966775b933fedbf : q11EdgeS004G012082P04AtanShifted.hi = N3.frac (164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanShifted_exact : atanS q11EdgeS004G012082P04AtanReduced = q11EdgeS004G012082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P04AtanReduced q11EdgeS004G012082P04AtanRatio q11EdgeS004G012082P04AtanIndex q11EdgeS004G012082P04AtanSeries q11EdgeS004G012082P04AtanShifted
    q11EdgeS004G012082P04AtanIndex_exact q11EdgeS004G012082P04AtanRatio_exact q11EdgeS004G012082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P04AtanSeries.lo = N3.frac (-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6890f2a882ca94e7
  have hBridge9 : q11EdgeS004G012082P04AtanSeries.hi = N3.frac (-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2b85079a293c3d40
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-133848333901288753079863922589003095498475035849704776378371625226970718761294353910876766922317070303306655714582918839894079785201580169262012733184885137 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G012082P04AtanSeries.lo) = N3.frac (821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-133848333884123327854157883429656579448098499269706760617085864892442840995500985299742178517252217712558111989623652593449227329287455757418900741064408687 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G012082P04AtanSeries.hi) = N3.frac (164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P04AtanShifted.lo = N3.frac (821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4586f8fd58b0ad7
  have hBridge21 : q11EdgeS004G012082P04AtanShifted.hi = N3.frac (164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1966775b933fedbf
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G012082P04AtanSeries.lo) = q11EdgeS004G012082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G012082P04AtanSeries.hi) = q11EdgeS004G012082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ab463faa845f2400 : q11EdgeS004G012082P04AtanPositive.lo = N3.frac (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97985e7df7cdc808 : q11EdgeS004G012082P04AtanPositive.hi = N3.frac (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G012082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P04AtanPositive_exact : atanP q11EdgeS004G012082P04AtanMagnitude = q11EdgeS004G012082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P04AtanMagnitude q11EdgeS004G012082P04AtanReduced q11EdgeS004G012082P04AtanShifted q11EdgeS004G012082P04AtanPositive
    q11EdgeS004G012082P04AtanReduced_exact q11EdgeS004G012082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P04AtanMagnitude = N3.frac (7780602908734838825371) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (7780602908734838825371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3959032325384838825370 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P04AtanShifted.lo = N3.frac (821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b4586f8fd58b0ad7
  have hBridge24 : q11EdgeS004G012082P04AtanShifted.hi = N3.frac (164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1966775b933fedbf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) - (164353257250425059296184464411510001925284236738212058113240298985215956794367091633779583720796472780109890154949525832893921107291654453893753921367350164684027106148493 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P04AtanShifted.hi) = N3.frac (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (821766286250488273962327616114372807878639069165610660415485630136315271050845033950753639810359100641394910990078871592335668762796711718124354277740673799546695790443839 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P04AtanShifted.lo) = N3.frac (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P04AtanPositive.lo = N3.frac (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab463faa845f2400
  have hBridge46 : q11EdgeS004G012082P04AtanPositive.hi = N3.frac (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97985e7df7cdc808
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P04AtanShifted.hi) = q11EdgeS004G012082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P04AtanShifted.lo) = q11EdgeS004G012082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P04AtanValue_exact : atanI q11EdgeS004G012082P04AtanArgument = q11EdgeS004G012082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P04AtanArgument q11EdgeS004G012082P04AtanMagnitude q11EdgeS004G012082P04AtanPositive q11EdgeS004G012082P04AtanValue
    q11EdgeS004G012082P04AtanMagnitude_exact q11EdgeS004G012082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P04AtanArgument = N3.frac (7780602908734838825371) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (7780602908734838825371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7780602908734838825371 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P04AtanPositive.lo = N3.frac (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ab463faa845f2400
  have hBridge10 : q11EdgeS004G012082P04AtanPositive.hi = N3.frac (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97985e7df7cdc808
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1225120443110 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 205451111732272484687409470790153840711657176654474110094902412277865496567545098472037025787287603073771409612767747166948575770962678642490507829702073553964986875772928 rfl
  have hInt13 : (401109950231520666533233714979735077589594494070672867616441886724564735446470351056860209924220308262045305792263684479855815598268211156631240511704303745069022691999603 : Int) * 1099511627776 < ((1225120443110 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 154533946697126222672805690082891090469003567886565571160651444352726170568803937965260096548699586278918264914883481833564586634089585835261405073773126446035013124227071 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P04AtanPositive.lo) = N3.frac (1225120443110) 1099511627776 := root129_rdn_cert (1225120443110 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1225120443112 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1027255570535595185453464072065720575139242224978795669896812553031890365964977766848688612002027409221753896260567145824001360367667312907438916903290416577758799956279295 rfl
  have hInt17 : (2005549751159240355193762907302587557379759963900640091512441817026114182184731025918210120093133530480313496804386859705230256628193897059513446947743902361162351022883521 : Int) * 1099511627776 ≤ (1225120443112 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 772669721611398351347611732299504080764061497726402736380956730121067969716767415337796999677908537541694476377688999178564451657594009481320647614085583422241200043720704 rfl
  have hBridge18 : (rup q11EdgeS004G012082P04AtanPositive.hi) = N3.frac (1225120443112) 1099511627776 := root129_rup_cert (1225120443112 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P04AtanValue.lo = N3.frac (612560221555) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G012082P04AtanValue.hi = N3.frac (153140055389) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1225120443110 : Int) * 549755813888 = (612560221555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P04AtanPositive.lo) = q11EdgeS004G012082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1225120443112 : Int) * 137438953472 = (153140055389 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P04AtanPositive.hi) = q11EdgeS004G012082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P04 : EV := ⟨⟨((-12449747231 : Rat) / 1099511627776), ((-3112436807 : Rat) / 274877906944)⟩, ⟨((977763836545 : Rat) / 2199023255552), ((977763836547 : Rat) / 2199023255552)⟩, ⟨((612560221555 : Rat) / 549755813888), ((153140055389 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS004G012082P04AtU_exact : edge q11EdgeS004G012082P04U q11EdgeS004G012082Y = q11EdgeS004G012082P04 := by
  refine q11Edge082_exact q11EdgeS004G012082P04U q11EdgeS004G012082Y q11EdgeS004G012082P04LogArgument q11EdgeS004G012082P04AtanArgument q11EdgeS004G012082P04LogValue q11EdgeS004G012082P04AtanValue q11EdgeS004G012082P04
    q11EdgeS004G012082P04LogArgument_exact q11EdgeS004G012082P04AtanArgument_exact q11EdgeS004G012082P04LogValue_exact q11EdgeS004G012082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P04U = N3.frac (7780602908734838825371) (5556984104937970645000) := rfl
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
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (7780602908734838825371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7780602908734838825371 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P04LogValue.lo = N3.frac (977763836545) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G012082P04LogValue.hi = N3.frac (977763836547) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (977763836545 : Int) * (2199023255552 : Int) = (977763836545 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.lo) = N3.frac (977763836545) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (977763836547 : Int) * (2199023255552 : Int) = (977763836547 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.hi) = N3.frac (977763836547) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P04AtanValue.lo = N3.frac (612560221555) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G012082P04AtanValue.hi = N3.frac (153140055389) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((977763836545 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1221259419007 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1221259419007) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7780602908734838825371 : Int) * (-1221259419007 : Int) * (12219937277491413006788109271040000 : Int) = (-9502134587845683509292373791226597 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.lo) - (1 : Rat))) = N3.frac (-9502134587845683509292373791226597) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (612560221555 : Int) * (4773412999020083205776605184 : Int) = (3657722067538979053295703125 : Int) * 1111396820987594129 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P04AtanValue.lo) = N3.frac (3657722067538979053295703125) (4773412999020083205776605184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4773412999020083205776605184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (12219937277491413006788109271040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-9502134587845683509292373791226597 : Int) * 4773412999020083205776605184 + (3657722067538979053295703125 : Int) * 12219937277491413006788109271040000) * (12219937277491413006788109271040000 : Int) = (-138366094945897132855373791226597 : Int) * 12219937277491413006788109271040000 * 4773412999020083205776605184 := rfl
  have hBridge57 : ((q11EdgeS004G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P04AtanValue.lo)) = N3.frac (-138366094945897132855373791226597) (12219937277491413006788109271040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((977763836547 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1221259419005 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1221259419005) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7780602908734838825371 : Int) * (-1221259419005 : Int) * (2443987455498282601357621854208000 : Int) = (-1900426917566024460694980822715171 : Int) * 5556984104937970645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.hi) - (1 : Rat))) = N3.frac (-1900426917566024460694980822715171) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1193353249755020801444151296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (153140055389 : Int) * (1193353249755020801444151296 : Int) = (914430516886237564333046875 : Int) * 1111396820987594129 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P04AtanValue.hi) = N3.frac (914430516886237564333046875) (1193353249755020801444151296) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1193353249755020801444151296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2443987455498282601357621854208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1900426917566024460694980822715171 : Int) * 1193353249755020801444151296 + (914430516886237564333046875 : Int) * 2443987455498282601357621854208000) * (2443987455498282601357621854208000 : Int) = (-27673218983009928940900822715171 : Int) * 2443987455498282601357621854208000 * 1193353249755020801444151296 := rfl
  have hBridge77 : ((q11EdgeS004G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P04AtanValue.hi)) = N3.frac (-27673218983009928940900822715171) (2443987455498282601357621854208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (12219937277491413006788109271040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-12449747231 : Int) * 12219937277491413006788109271040000 ≤ (-138366094945897132855373791226597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 470474509074279620371613355081728 rfl
  have hInt80 : (-138366094945897132855373791226597 : Int) * 1099511627776 < ((-12449747231 : Int)+1) * 12219937277491413006788109271040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11749462768417133386416495915958271 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P04AtanValue.lo))) = N3.frac (-12449747231) 1099511627776 := root129_rdn_cert (-12449747231 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2443987455498282601357621854208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-12449747228 : Int)-1) * 2443987455498282601357621854208000 < (-27673218983009928940900822715171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1989554372731009030120627769442303 rfl
  have hInt84 : (-27673218983009928940900822715171 : Int) * 1099511627776 ≤ (-12449747228 : Int) * 2443987455498282601357621854208000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454433082767273571236994084765696 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P04AtanValue.hi))) = N3.frac (-12449747228) 1099511627776 := root129_rup_cert (-12449747228 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P04.g.lo = N3.frac (-12449747231) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-12449747231 : Int) * 1099511627776 = (-12449747231 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P04AtanValue.lo))) = q11EdgeS004G012082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P04.g.hi = N3.frac (-3112436807) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-12449747228 : Int) * 274877906944 = (-3112436807 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P04AtanValue.hi))) = q11EdgeS004G012082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P04.l.lo = N3.frac (977763836545) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (977763836545 : Int) * 2199023255552 = (977763836545 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.lo) = q11EdgeS004G012082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P04.l.hi = N3.frac (977763836547) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (977763836547 : Int) * 2199023255552 = (977763836547 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P04LogValue.hi) = q11EdgeS004G012082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P04.a.lo = N3.frac (612560221555) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (612560221555 : Int) * 549755813888 = (612560221555 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G012082P04AtanValue.lo = q11EdgeS004G012082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P04.a.hi = N3.frac (153140055389) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (153140055389 : Int) * 137438953472 = (153140055389 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS004G012082P04AtanValue.hi = q11EdgeS004G012082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P04_exact : edge (q11EdgeS004G012082X - pinnedEdge 4) q11EdgeS004G012082Y = q11EdgeS004G012082P04 := by
  rw [q11EdgeS004G012082P04U_exact]
  exact q11EdgeS004G012082P04AtU_exact

end Li2Lean.P0.Q11Data
end
