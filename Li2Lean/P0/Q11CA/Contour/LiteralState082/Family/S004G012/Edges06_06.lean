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
def q11EdgeS004G012082P06U : Rat := ((6391356882500346164121 : Rat) / 5556984104937970645000)
def q11EdgeS004G012082P06LogArgument : Rat := ((55453844523010603020346955945394598667702641 : Rat) / 30880072342533258745447043090881716025000000)
def q11EdgeS004G012082P06AtanArgument : Rat := ((6391356882500346164121 : Rat) / 3821570583350000000000)
theorem q11EdgeS004G012082P06U_exact : q11EdgeS004G012082X - pinnedEdge 6 = q11EdgeS004G012082P06U := by
  have hBridge1 : q11EdgeS004G012082X = N3.frac (11948340987438316809121) (5556984104937970645000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11948340987438316809121 : Int) * 32 - (32 : Int) * 5556984104937970645000) * (5556984104937970645000 : Int) = (6391356882500346164121 : Int) * 5556984104937970645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G012082X - pinnedEdge 6) = N3.frac (6391356882500346164121) (5556984104937970645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G012082P06U = N3.frac (6391356882500346164121) (5556984104937970645000) := rfl
  have hInt9 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6391356882500346164121 : Int) * 5556984104937970645000 = (6391356882500346164121 : Int) * 5556984104937970645000 := rfl
  have hBridge12 : (q11EdgeS004G012082X - pinnedEdge 6) = q11EdgeS004G012082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G012082P06LogArgument_exact : q11EdgeS004G012082P06U ^ 2 + q11EdgeS004G012082Y ^ 2 = q11EdgeS004G012082P06LogArgument := by
  have hBridge1 : q11EdgeS004G012082P06U = N3.frac (6391356882500346164121) (5556984104937970645000) := rfl
  have hInt2 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6391356882500346164121 : Int) * (6391356882500346164121 : Int) * (30880072342533258745447043090881716025000000 : Int) = (40849442799484543723124455945394598667702641 : Int) * 5556984104937970645000 * 5556984104937970645000 := rfl
  have hBridge6 : (q11EdgeS004G012082P06U * q11EdgeS004G012082P06U) = N3.frac (40849442799484543723124455945394598667702641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06U ^ 2) = (q11EdgeS004G012082P06U * q11EdgeS004G012082P06U) := pow_two q11EdgeS004G012082P06U
  have hBridge8 : (q11EdgeS004G012082P06U ^ 2) = N3.frac (40849442799484543723124455945394598667702641) (30880072342533258745447043090881716025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((40849442799484543723124455945394598667702641 : Int) * 1235202893701330349817881723635268641 + (584176068941042371888900000000000000 : Int) * 30880072342533258745447043090881716025000000) * (30880072342533258745447043090881716025000000 : Int) = (55453844523010603020346955945394598667702641 : Int) * 30880072342533258745447043090881716025000000 * 1235202893701330349817881723635268641 := rfl
  have hBridge21 : ((q11EdgeS004G012082P06U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = N3.frac (55453844523010603020346955945394598667702641) (30880072342533258745447043090881716025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G012082P06LogArgument = N3.frac (55453844523010603020346955945394598667702641) (30880072342533258745447043090881716025000000) := rfl
  have hInt23 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55453844523010603020346955945394598667702641 : Int) * 30880072342533258745447043090881716025000000 = (55453844523010603020346955945394598667702641 : Int) * 30880072342533258745447043090881716025000000 := rfl
  have hBridge26 : ((q11EdgeS004G012082P06U ^ 2) + (q11EdgeS004G012082Y ^ 2)) = q11EdgeS004G012082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G012082P06AtanArgument_exact : q11EdgeS004G012082P06U / q11EdgeS004G012082Y = q11EdgeS004G012082P06AtanArgument := by
  have hBridge1 : q11EdgeS004G012082P06U = N3.frac (6391356882500346164121) (5556984104937970645000) := rfl
  have hBridge2 : q11EdgeS004G012082Y = N3.frac (764314116670000000) (1111396820987594129) := rfl
  have hInt3 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (764314116670000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6391356882500346164121 : Int) * 1111396820987594129 * (3821570583350000000000 : Int) = (6391356882500346164121 : Int) * 5556984104937970645000 * (764314116670000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G012082P06U / q11EdgeS004G012082Y) = N3.frac (6391356882500346164121) (3821570583350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G012082P06AtanArgument = N3.frac (6391356882500346164121) (3821570583350000000000) := rfl
  have hInt10 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6391356882500346164121 : Int) * 3821570583350000000000 = (6391356882500346164121 : Int) * 3821570583350000000000 := rfl
  have hBridge13 : (q11EdgeS004G012082P06U / q11EdgeS004G012082Y) = q11EdgeS004G012082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G012082P06LogK : Int := 1
def q11EdgeS004G012082P06LogDown : Rat := ((987240997715 : Rat) / 1099511627776)
def q11EdgeS004G012082P06LogUp : Rat := ((246810249429 : Rat) / 274877906944)
def q11EdgeS004G012082P06LogY : Rat := ((-112270630061 : Rat) / 2086752625491)
theorem q11EdgeS004G012082P06LogK_exact : logRed q11EdgeS004G012082P06LogArgument = q11EdgeS004G012082P06LogK := by
  have hBridge1 : q11EdgeS004G012082P06LogArgument = N3.frac (55453844523010603020346955945394598667702641) (30880072342533258745447043090881716025000000) := rfl
  have hInt2 : (30880072342533258745447043090881716025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11773257952720126620915325079877583476717039 : Int) * 55453844523010603020346955945394598667702641 + (21142191922270651522629253344435792653774518 : Int) * 30880072342533258745447043090881716025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G012082P06LogArgument.num = (55453844523010603020346955945394598667702641 : Int) ∧ q11EdgeS004G012082P06LogArgument.den = (30880072342533258745447043090881716025000000 : Nat) := N3.canonical hInt2 (-11773257952720126620915325079877583476717039) (21142191922270651522629253344435792653774518) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55453844523010603020346955945394598667702641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55453844523010603020346955945394598667702641 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55453844523010603020346955945394598667702641 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (55453844523010603020346955945394598667702641 : Int) * 1 * (61760144685066517490894086181763432050000000 : Int) = (55453844523010603020346955945394598667702641 : Int) * 30880072342533258745447043090881716025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G012082P06LogArgument / pow2z (1 : Int)) = N3.frac (55453844523010603020346955945394598667702641) (61760144685066517490894086181763432050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (55453844523010603020346955945394598667702641 : Int) * 3 ≤ (4 : Int) * 61760144685066517490894086181763432050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80679045171234260902535476890869932196892077 rfl
  have hBridge42 : (q11EdgeS004G012082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (61760144685066517490894086181763432050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 61760144685066517490894086181763432049999999 rfl
  have hInt45 : (2 : Int) * 61760144685066517490894086181763432050000000 ≤ (55453844523010603020346955945394598667702641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42841244198898774079252695472656931903107923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G012082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G012082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G012082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55453844523010603020346955945394598667702641 : Int) - (Nat.log2 30880072342533258745447043090881716025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G012082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G012082P06LogDown_exact : rdn (q11EdgeS004G012082P06LogArgument / pow2z q11EdgeS004G012082P06LogK) = q11EdgeS004G012082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogArgument = N3.frac (55453844523010603020346955945394598667702641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61760144685066517490894086181763432050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55453844523010603020346955945394598667702641 : Int) * 1 * (61760144685066517490894086181763432050000000 : Int) = (55453844523010603020346955945394598667702641 : Int) * 30880072342533258745447043090881716025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P06LogArgument / pow2z q11EdgeS004G012082P06LogK) = N3.frac (55453844523010603020346955945394598667702641) (61760144685066517490894086181763432050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (61760144685066517490894086181763432050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (987240997715 : Int) * 61760144685066517490894086181763432050000000 ≤ (55453844523010603020346955945394598667702641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24787226158247510330050656619363958494156416 rfl
  have hInt18 : (55453844523010603020346955945394598667702641 : Int) * 1099511627776 < ((987240997715 : Int)+1) * 61760144685066517490894086181763432050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36972918526819007160843429562399473555843583 rfl
  have hBridge19 : (rdn (q11EdgeS004G012082P06LogArgument / pow2z q11EdgeS004G012082P06LogK)) = N3.frac (987240997715) 1099511627776 := root129_rdn_cert (987240997715 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P06LogDown = N3.frac (987240997715) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987240997715 : Int) * 1099511627776 = (987240997715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G012082P06LogArgument / pow2z q11EdgeS004G012082P06LogK)) = q11EdgeS004G012082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P06LogUp_exact : rup (q11EdgeS004G012082P06LogArgument / pow2z q11EdgeS004G012082P06LogK) = q11EdgeS004G012082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G012082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G012082P06LogK]
  have hBridge8 : pow2z q11EdgeS004G012082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogArgument = N3.frac (55453844523010603020346955945394598667702641) (30880072342533258745447043090881716025000000) := rfl
  have hInt10 : (30880072342533258745447043090881716025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (61760144685066517490894086181763432050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55453844523010603020346955945394598667702641 : Int) * 1 * (61760144685066517490894086181763432050000000 : Int) = (55453844523010603020346955945394598667702641 : Int) * 30880072342533258745447043090881716025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P06LogArgument / pow2z q11EdgeS004G012082P06LogK) = N3.frac (55453844523010603020346955945394598667702641) (61760144685066517490894086181763432050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (61760144685066517490894086181763432050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((987240997716 : Int)-1) * 61760144685066517490894086181763432050000000 < (55453844523010603020346955945394598667702641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24787226158247510330050656619363958494156415 rfl
  have hInt18 : (55453844523010603020346955945394598667702641 : Int) * 1099511627776 ≤ (987240997716 : Int) * 61760144685066517490894086181763432050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36972918526819007160843429562399473555843584 rfl
  have hBridge19 : (rup (q11EdgeS004G012082P06LogArgument / pow2z q11EdgeS004G012082P06LogK)) = N3.frac (987240997716) 1099511627776 := root129_rup_cert (987240997716 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G012082P06LogUp = N3.frac (246810249429) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987240997716 : Int) * 274877906944 = (246810249429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G012082P06LogArgument / pow2z q11EdgeS004G012082P06LogK)) = q11EdgeS004G012082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G012082P06LogY_exact : logCoordinate q11EdgeS004G012082P06LogDown = q11EdgeS004G012082P06LogY := by
  have hBridge1 : q11EdgeS004G012082P06LogDown = N3.frac (987240997715) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((987240997715 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-112270630061 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G012082P06LogDown - (1 : Rat)) = N3.frac (-112270630061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((987240997715 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2086752625491 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G012082P06LogDown + (1 : Rat)) = N3.frac (2086752625491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-112270630061 : Int) * 1099511627776 * (2086752625491 : Int) = (-112270630061 : Int) * 1099511627776 * (2086752625491 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G012082P06LogDown - (1 : Rat)) / (q11EdgeS004G012082P06LogDown + (1 : Rat))) = N3.frac (-112270630061) (2086752625491) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G012082P06LogDown = ((q11EdgeS004G012082P06LogDown - (1 : Rat)) / (q11EdgeS004G012082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G012082P06LogDown = N3.frac (-112270630061) (2086752625491) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt23 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-112270630061 : Int) * 2086752625491 = (-112270630061 : Int) * 2086752625491 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G012082P06LogDown = q11EdgeS004G012082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G012082P06LogH0 : Rat := ((67042078549657180021758646626608469000659640791383981882473143257272372481503262882823398382871109264161542511635352915440908 : Rat) / 66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265)
def q11EdgeS004G012082P06LogH1 : Rat := ((5135939374497253178744717065115470321348407267731660128003454645866205368258674334853712275364972883 : Rat) / 15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065)
def q11EdgeS004G012082P06LogH2 : Rat := ((707901872494542743139591333164772152286405875444474306758948743566341545568 : Rat) / 3532189796232338844126452192025843722654394287575199655620603587336924778865)
def q11EdgeS004G012082P06LogH3 : Rat := ((23228064157755178197279896900512469751628960204079 : Rat) / 162230344378305733295209479010126730198979038582133)
def q11EdgeS004G012082P06LogH4 : Rat := ((592757332954296839316980 : Rat) / 5322211302214377636989099)
def q11EdgeS004G012082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P06LogP1 : Rat := ((12604694374293916863721 : Rat) / 4354536519993581702991081)
def q11EdgeS004G012082P06LogP2 : Rat := ((158878320269356716353222013934087588885965841 : Rat) / 18961988303957812982556952092092734698581965548561)
def q11EdgeS004G012082P06LogP3 : Rat := ((2002612669696427784823401225820669445222880948547952430298658154361 : Rat) / 82570670561275453499059921372032710399713113216043628313208915028655384441)
def q11EdgeS004G012082P06LogP4 : Rat := ((25242320651612285222385920966318953219255786715950721641630499325313001725098487418837281 : Rat) / 359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721)
def q11EdgeS004G012082P06LogP5 : Rat := ((318171737111500529290852868815606538043449247689851374434732729422278305503836402937833267474142724167951182601 : Rat) / 1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401)
def q11EdgeS004G012082P06LogP6 : Rat := ((4010457504828653771346910104471234744889420217430875190743681085237133510689126083307009946566321970304025851388046787626318903318321 : Rat) / 6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481)
theorem q11EdgeS004G012082P06LogH6_exact : hsum (q11EdgeS004G012082P06LogY ^ 2) 6 0 = q11EdgeS004G012082P06LogH6 := by
  have hBridge1 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt2 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge6 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge8 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G012082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G012082P06LogH5_exact : hsum (q11EdgeS004G012082P06LogY ^ 2) 5 1 = q11EdgeS004G012082P06LogH5 := by
  have hBridge1 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt2 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge6 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge8 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12604694374293916863721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4354536519993581702991081 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH6)) = q11EdgeS004G012082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 5 0 q11EdgeS004G012082P06LogH6 q11EdgeS004G012082P06LogH5 q11EdgeS004G012082P06LogH6_exact hBridge32
theorem q11EdgeS004G012082P06LogH4_exact : hsum (q11EdgeS004G012082P06LogY ^ 2) 4 2 = q11EdgeS004G012082P06LogH4 := by
  have hBridge1 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt2 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge6 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge8 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogH4 = N3.frac (592757332954296839316980) (5322211302214377636989099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47899901719929398732901891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12604694374293916863721 : Int) * (1 : Int) * (47899901719929398732901891 : Int) = (12604694374293916863721 : Int) * 4354536519993581702991081 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH5) = N3.frac (12604694374293916863721) (47899901719929398732901891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47899901719929398732901891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5322211302214377636989099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47899901719929398732901891 + (12604694374293916863721 : Int) * 9) * (5322211302214377636989099 : Int) = (592757332954296839316980 : Int) * 9 * 47899901719929398732901891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH5)) = N3.frac (592757332954296839316980) (5322211302214377636989099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5322211302214377636989099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5322211302214377636989099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (592757332954296839316980 : Int) * 5322211302214377636989099 = (592757332954296839316980 : Int) * 5322211302214377636989099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH5)) = q11EdgeS004G012082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 4 1 q11EdgeS004G012082P06LogH5 q11EdgeS004G012082P06LogH4 q11EdgeS004G012082P06LogH5_exact hBridge32
theorem q11EdgeS004G012082P06LogH3_exact : hsum (q11EdgeS004G012082P06LogY ^ 2) 3 3 = q11EdgeS004G012082P06LogH3 := by
  have hBridge1 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt2 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge6 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge8 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogH3 = N3.frac (23228064157755178197279896900512469751628960204079) (162230344378305733295209479010126730198979038582133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P06LogH4 = N3.frac (592757332954296839316980) (5322211302214377636989099) := rfl
  have hInt19 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5322211302214377636989099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23175763482615104756458497001446675742711291226019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12604694374293916863721 : Int) * (592757332954296839316980 : Int) * (23175763482615104756458497001446675742711291226019 : Int) = (7471525020010491545914271295113429845381282580 : Int) * 4354536519993581702991081 * 5322211302214377636989099 := rfl
  have hBridge23 : ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH4) = N3.frac (7471525020010491545914271295113429845381282580) (23175763482615104756458497001446675742711291226019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23175763482615104756458497001446675742711291226019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162230344378305733295209479010126730198979038582133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23175763482615104756458497001446675742711291226019 + (7471525020010491545914271295113429845381282580 : Int) * 7) * (162230344378305733295209479010126730198979038582133 : Int) = (23228064157755178197279896900512469751628960204079 : Int) * 7 * 23175763482615104756458497001446675742711291226019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH4)) = N3.frac (23228064157755178197279896900512469751628960204079) (162230344378305733295209479010126730198979038582133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162230344378305733295209479010126730198979038582133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162230344378305733295209479010126730198979038582133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23228064157755178197279896900512469751628960204079 : Int) * 162230344378305733295209479010126730198979038582133 = (23228064157755178197279896900512469751628960204079 : Int) * 162230344378305733295209479010126730198979038582133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH4)) = q11EdgeS004G012082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 3 2 q11EdgeS004G012082P06LogH4 q11EdgeS004G012082P06LogH3 q11EdgeS004G012082P06LogH4_exact hBridge32
theorem q11EdgeS004G012082P06LogH2_exact : hsum (q11EdgeS004G012082P06LogY ^ 2) 2 4 = q11EdgeS004G012082P06LogH2 := by
  have hBridge1 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt2 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge6 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge8 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogH2 = N3.frac (707901872494542743139591333164772152286405875444474306758948743566341545568) (3532189796232338844126452192025843722654394287575199655620603587336924778865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P06LogH3 = N3.frac (23228064157755178197279896900512469751628960204079) (162230344378305733295209479010126730198979038582133) := rfl
  have hInt19 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162230344378305733295209479010126730198979038582133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (706437959246467768825290438405168744530878857515039931124120717467384955773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12604694374293916863721 : Int) * (23228064157755178197279896900512469751628960204079 : Int) * (706437959246467768825290438405168744530878857515039931124120717467384955773 : Int) = (292782649614994862860178951920681551105403585886875126965605219791317959 : Int) * 4354536519993581702991081 * 162230344378305733295209479010126730198979038582133 := rfl
  have hBridge23 : ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH3) = N3.frac (292782649614994862860178951920681551105403585886875126965605219791317959) (706437959246467768825290438405168744530878857515039931124120717467384955773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (706437959246467768825290438405168744530878857515039931124120717467384955773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3532189796232338844126452192025843722654394287575199655620603587336924778865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 706437959246467768825290438405168744530878857515039931124120717467384955773 + (292782649614994862860178951920681551105403585886875126965605219791317959 : Int) * 5) * (3532189796232338844126452192025843722654394287575199655620603587336924778865 : Int) = (707901872494542743139591333164772152286405875444474306758948743566341545568 : Int) * 5 * 706437959246467768825290438405168744530878857515039931124120717467384955773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH3)) = N3.frac (707901872494542743139591333164772152286405875444474306758948743566341545568) (3532189796232338844126452192025843722654394287575199655620603587336924778865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3532189796232338844126452192025843722654394287575199655620603587336924778865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3532189796232338844126452192025843722654394287575199655620603587336924778865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (707901872494542743139591333164772152286405875444474306758948743566341545568 : Int) * 3532189796232338844126452192025843722654394287575199655620603587336924778865 = (707901872494542743139591333164772152286405875444474306758948743566341545568 : Int) * 3532189796232338844126452192025843722654394287575199655620603587336924778865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH3)) = q11EdgeS004G012082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 2 3 q11EdgeS004G012082P06LogH3 q11EdgeS004G012082P06LogH2 q11EdgeS004G012082P06LogH3_exact hBridge32
theorem q11EdgeS004G012082P06LogH1_exact : hsum (q11EdgeS004G012082P06LogY ^ 2) 1 5 = q11EdgeS004G012082P06LogH1 := by
  have hBridge1 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt2 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge6 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge8 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogH1 = N3.frac (5135939374497253178744717065115470321348407267731660128003454645866205368258674334853712275364972883) (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P06LogH2 = N3.frac (707901872494542743139591333164772152286405875444474306758948743566341545568) (3532189796232338844126452192025843722654394287575199655620603587336924778865) := rfl
  have hInt19 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3532189796232338844126452192025843722654394287575199655620603587336924778865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12604694374293916863721 : Int) * (707901872494542743139591333164772152286405875444474306758948743566341545568 : Int) * (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 : Int) = (8922886749784092558339953211552731936465754419217089458045978657307189862243446818003250367538528 : Int) * 4354536519993581702991081 * 3532189796232338844126452192025843722654394287575199655620603587336924778865 := rfl
  have hBridge23 : ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH2) = N3.frac (8922886749784092558339953211552731936465754419217089458045978657307189862243446818003250367538528) (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 + (8922886749784092558339953211552731936465754419217089458045978657307189862243446818003250367538528 : Int) * 3) * (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 : Int) = (5135939374497253178744717065115470321348407267731660128003454645866205368258674334853712275364972883 : Int) * 3 * 15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH2)) = N3.frac (5135939374497253178744717065115470321348407267731660128003454645866205368258674334853712275364972883) (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5135939374497253178744717065115470321348407267731660128003454645866205368258674334853712275364972883 : Int) * 15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 = (5135939374497253178744717065115470321348407267731660128003454645866205368258674334853712275364972883 : Int) * 15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH2)) = q11EdgeS004G012082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 1 4 q11EdgeS004G012082P06LogH2 q11EdgeS004G012082P06LogH1 q11EdgeS004G012082P06LogH2_exact hBridge32
theorem q11EdgeS004G012082P06LogH0_exact : hsum (q11EdgeS004G012082P06LogY ^ 2) 0 6 = q11EdgeS004G012082P06LogH0 := by
  have hBridge1 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt2 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge6 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge8 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G012082P06LogH0 = N3.frac (67042078549657180021758646626608469000659640791383981882473143257272372481503262882823398382871109264161542511635352915440908) (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G012082P06LogH1 = N3.frac (5135939374497253178744717065115470321348407267731660128003454645866205368258674334853712275364972883) (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065) := rfl
  have hInt19 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12604694374293916863721 : Int) * (5135939374497253178744717065115470321348407267731660128003454645866205368258674334853712275364972883 : Int) * (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 : Int) = (64736946140440145413790578718308705479340487955006548052995556937953401956984972364450662633860931366322051802389571477643 : Int) * 4354536519993581702991081 * 15381049463242407258559131335711752768235824539937329115636226001626694535189292664107127074992303065 := rfl
  have hBridge23 : ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH1) = N3.frac (64736946140440145413790578718308705479340487955006548052995556937953401956984972364450662633860931366322051802389571477643) (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 + (64736946140440145413790578718308705479340487955006548052995556937953401956984972364450662633860931366322051802389571477643 : Int) * 1) * (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 : Int) = (67042078549657180021758646626608469000659640791383981882473143257272372481503262882823398382871109264161542511635352915440908 : Int) * 1 * 66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH1)) = N3.frac (67042078549657180021758646626608469000659640791383981882473143257272372481503262882823398382871109264161542511635352915440908) (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67042078549657180021758646626608469000659640791383981882473143257272372481503262882823398382871109264161542511635352915440908 : Int) * 66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 = (67042078549657180021758646626608469000659640791383981882473143257272372481503262882823398382871109264161542511635352915440908 : Int) * 66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G012082P06LogY ^ 2) * q11EdgeS004G012082P06LogH1)) = q11EdgeS004G012082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 0 5 q11EdgeS004G012082P06LogH1 q11EdgeS004G012082P06LogH0 q11EdgeS004G012082P06LogH1_exact hBridge32
theorem q11EdgeS004G012082P06LogP0_exact : (q11EdgeS004G012082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P06LogP0 := by
  have hBridge1 : q11EdgeS004G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G012082P06LogP1_exact : (q11EdgeS004G012082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P06LogP1 := by
  have hBridge1 : q11EdgeS004G012082P06LogP1 = N3.frac (12604694374293916863721) (4354536519993581702991081) := rfl
  have hBridge2 : q11EdgeS004G012082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt4 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge8 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge10 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12604694374293916863721 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 1 * 4354536519993581702991081 := rfl
  have hBridge15 : (q11EdgeS004G012082P06LogP0 * (q11EdgeS004G012082P06LogY ^ 2)) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12604694374293916863721 : Int) * 4354536519993581702991081 = (12604694374293916863721 : Int) * 4354536519993581702991081 := rfl
  have hBridge19 : (q11EdgeS004G012082P06LogP0 * (q11EdgeS004G012082P06LogY ^ 2)) = q11EdgeS004G012082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 0 q11EdgeS004G012082P06LogP0 q11EdgeS004G012082P06LogP1 q11EdgeS004G012082P06LogP0_exact hBridge19
theorem q11EdgeS004G012082P06LogP2_exact : (q11EdgeS004G012082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P06LogP2 := by
  have hBridge1 : q11EdgeS004G012082P06LogP2 = N3.frac (158878320269356716353222013934087588885965841) (18961988303957812982556952092092734698581965548561) := rfl
  have hBridge2 : q11EdgeS004G012082P06LogP1 = N3.frac (12604694374293916863721) (4354536519993581702991081) := rfl
  have hBridge3 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt4 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge8 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge10 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge9.trans hBridge8
  have hInt11 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (18961988303957812982556952092092734698581965548561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12604694374293916863721 : Int) * (12604694374293916863721 : Int) * (18961988303957812982556952092092734698581965548561 : Int) = (158878320269356716353222013934087588885965841 : Int) * 4354536519993581702991081 * 4354536519993581702991081 := rfl
  have hBridge15 : (q11EdgeS004G012082P06LogP1 * (q11EdgeS004G012082P06LogY ^ 2)) = N3.frac (158878320269356716353222013934087588885965841) (18961988303957812982556952092092734698581965548561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (18961988303957812982556952092092734698581965548561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (18961988303957812982556952092092734698581965548561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (158878320269356716353222013934087588885965841 : Int) * 18961988303957812982556952092092734698581965548561 = (158878320269356716353222013934087588885965841 : Int) * 18961988303957812982556952092092734698581965548561 := rfl
  have hBridge19 : (q11EdgeS004G012082P06LogP1 * (q11EdgeS004G012082P06LogY ^ 2)) = q11EdgeS004G012082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 1 q11EdgeS004G012082P06LogP1 q11EdgeS004G012082P06LogP2 q11EdgeS004G012082P06LogP1_exact hBridge19
theorem q11EdgeS004G012082P06LogP3_exact : (q11EdgeS004G012082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P06LogP3 := by
  have hBridge1 : q11EdgeS004G012082P06LogP3 = N3.frac (2002612669696427784823401225820669445222880948547952430298658154361) (82570670561275453499059921372032710399713113216043628313208915028655384441) := rfl
  have hBridge2 : q11EdgeS004G012082P06LogP2 = N3.frac (158878320269356716353222013934087588885965841) (18961988303957812982556952092092734698581965548561) := rfl
  have hBridge3 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt4 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge8 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge10 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge9.trans hBridge8
  have hInt11 : (18961988303957812982556952092092734698581965548561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (82570670561275453499059921372032710399713113216043628313208915028655384441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (158878320269356716353222013934087588885965841 : Int) * (12604694374293916863721 : Int) * (82570670561275453499059921372032710399713113216043628313208915028655384441 : Int) = (2002612669696427784823401225820669445222880948547952430298658154361 : Int) * 18961988303957812982556952092092734698581965548561 * 4354536519993581702991081 := rfl
  have hBridge15 : (q11EdgeS004G012082P06LogP2 * (q11EdgeS004G012082P06LogY ^ 2)) = N3.frac (2002612669696427784823401225820669445222880948547952430298658154361) (82570670561275453499059921372032710399713113216043628313208915028655384441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (82570670561275453499059921372032710399713113216043628313208915028655384441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (82570670561275453499059921372032710399713113216043628313208915028655384441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2002612669696427784823401225820669445222880948547952430298658154361 : Int) * 82570670561275453499059921372032710399713113216043628313208915028655384441 = (2002612669696427784823401225820669445222880948547952430298658154361 : Int) * 82570670561275453499059921372032710399713113216043628313208915028655384441 := rfl
  have hBridge19 : (q11EdgeS004G012082P06LogP2 * (q11EdgeS004G012082P06LogY ^ 2)) = q11EdgeS004G012082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 2 q11EdgeS004G012082P06LogP2 q11EdgeS004G012082P06LogP3 q11EdgeS004G012082P06LogP2_exact hBridge19
theorem q11EdgeS004G012082P06LogP4_exact : (q11EdgeS004G012082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P06LogP4 := by
  have hBridge1 : q11EdgeS004G012082P06LogP4 = N3.frac (25242320651612285222385920966318953219255786715950721641630499325313001725098487418837281) (359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721) := rfl
  have hBridge2 : q11EdgeS004G012082P06LogP3 = N3.frac (2002612669696427784823401225820669445222880948547952430298658154361) (82570670561275453499059921372032710399713113216043628313208915028655384441) := rfl
  have hBridge3 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt4 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge8 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge10 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge9.trans hBridge8
  have hInt11 : (82570670561275453499059921372032710399713113216043628313208915028655384441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2002612669696427784823401225820669445222880948547952430298658154361 : Int) * (12604694374293916863721 : Int) * (359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721 : Int) = (25242320651612285222385920966318953219255786715950721641630499325313001725098487418837281 : Int) * 82570670561275453499059921372032710399713113216043628313208915028655384441 * 4354536519993581702991081 := rfl
  have hBridge15 : (q11EdgeS004G012082P06LogP3 * (q11EdgeS004G012082P06LogY ^ 2)) = N3.frac (25242320651612285222385920966318953219255786715950721641630499325313001725098487418837281) (359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25242320651612285222385920966318953219255786715950721641630499325313001725098487418837281 : Int) * 359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721 = (25242320651612285222385920966318953219255786715950721641630499325313001725098487418837281 : Int) * 359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721 := rfl
  have hBridge19 : (q11EdgeS004G012082P06LogP3 * (q11EdgeS004G012082P06LogY ^ 2)) = q11EdgeS004G012082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 3 q11EdgeS004G012082P06LogP3 q11EdgeS004G012082P06LogP4 q11EdgeS004G012082P06LogP3_exact hBridge19
theorem q11EdgeS004G012082P06LogP5_exact : (q11EdgeS004G012082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P06LogP5 := by
  have hBridge1 : q11EdgeS004G012082P06LogP5 = N3.frac (318171737111500529290852868815606538043449247689851374434732729422278305503836402937833267474142724167951182601) (1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401) := rfl
  have hBridge2 : q11EdgeS004G012082P06LogP4 = N3.frac (25242320651612285222385920966318953219255786715950721641630499325313001725098487418837281) (359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721) := rfl
  have hBridge3 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt4 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge8 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge10 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge9.trans hBridge8
  have hInt11 : (359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25242320651612285222385920966318953219255786715950721641630499325313001725098487418837281 : Int) * (12604694374293916863721 : Int) * (1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401 : Int) = (318171737111500529290852868815606538043449247689851374434732729422278305503836402937833267474142724167951182601 : Int) * 359557000439432896953330342912742272504214080154379122183703984453611041082347101238867905649170721 * 4354536519993581702991081 := rfl
  have hBridge15 : (q11EdgeS004G012082P06LogP4 * (q11EdgeS004G012082P06LogY ^ 2)) = N3.frac (318171737111500529290852868815606538043449247689851374434732729422278305503836402937833267474142724167951182601) (1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (318171737111500529290852868815606538043449247689851374434732729422278305503836402937833267474142724167951182601 : Int) * 1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401 = (318171737111500529290852868815606538043449247689851374434732729422278305503836402937833267474142724167951182601 : Int) * 1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401 := rfl
  have hBridge19 : (q11EdgeS004G012082P06LogP4 * (q11EdgeS004G012082P06LogY ^ 2)) = q11EdgeS004G012082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 4 q11EdgeS004G012082P06LogP4 q11EdgeS004G012082P06LogP5 q11EdgeS004G012082P06LogP4_exact hBridge19
theorem q11EdgeS004G012082P06LogP6_exact : (q11EdgeS004G012082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P06LogP6 := by
  have hBridge1 : q11EdgeS004G012082P06LogP6 = N3.frac (4010457504828653771346910104471234744889420217430875190743681085237133510689126083307009946566321970304025851388046787626318903318321) (6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481) := rfl
  have hBridge2 : q11EdgeS004G012082P06LogP5 = N3.frac (318171737111500529290852868815606538043449247689851374434732729422278305503836402937833267474142724167951182601) (1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401) := rfl
  have hBridge3 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hInt4 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge8 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge10 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge9.trans hBridge8
  have hInt11 : (1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (318171737111500529290852868815606538043449247689851374434732729422278305503836402937833267474142724167951182601 : Int) * (12604694374293916863721 : Int) * (6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481 : Int) = (4010457504828653771346910104471234744889420217430875190743681085237133510689126083307009946566321970304025851388046787626318903318321 : Int) * 1565704089432858854252217414106523227679539487612625397428003452735090316145237665439300076576974636351057101658432909339401 * 4354536519993581702991081 := rfl
  have hBridge15 : (q11EdgeS004G012082P06LogP5 * (q11EdgeS004G012082P06LogY ^ 2)) = N3.frac (4010457504828653771346910104471234744889420217430875190743681085237133510689126083307009946566321970304025851388046787626318903318321) (6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4010457504828653771346910104471234744889420217430875190743681085237133510689126083307009946566321970304025851388046787626318903318321 : Int) * 6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481 = (4010457504828653771346910104471234744889420217430875190743681085237133510689126083307009946566321970304025851388046787626318903318321 : Int) * 6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481 := rfl
  have hBridge19 : (q11EdgeS004G012082P06LogP5 * (q11EdgeS004G012082P06LogY ^ 2)) = q11EdgeS004G012082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06LogY ^ 2) 5 q11EdgeS004G012082P06LogP5 q11EdgeS004G012082P06LogP6 q11EdgeS004G012082P06LogP5_exact hBridge19
def q11EdgeS004G012082P06LogPositive : QI := ⟨((160924515433 : Rat) / 274877906944), ((321849030867 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082P06LogPositive_exact : logPos q11EdgeS004G012082P06LogArgument q11EdgeS004G012082P06LogK = q11EdgeS004G012082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G012082P06LogArgument q11EdgeS004G012082P06LogK q11EdgeS004G012082P06LogDown q11EdgeS004G012082P06LogUp q11EdgeS004G012082P06LogY q11EdgeS004G012082P06LogH0 q11EdgeS004G012082P06LogP6 q11EdgeS004G012082P06LogPositive
    q11EdgeS004G012082P06LogDown_exact q11EdgeS004G012082P06LogUp_exact q11EdgeS004G012082P06LogY_exact q11EdgeS004G012082P06LogH0_exact q11EdgeS004G012082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P06LogDown = N3.frac (987240997715) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P06LogUp = N3.frac (246810249429) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G012082P06LogY = N3.frac (-112270630061) (2086752625491) := rfl
  have hBridge7 : q11EdgeS004G012082P06LogH0 = N3.frac (67042078549657180021758646626608469000659640791383981882473143257272372481503262882823398382871109264161542511635352915440908) (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265) := rfl
  have hBridge8 : q11EdgeS004G012082P06LogP6 = N3.frac (4010457504828653771346910104471234744889420217430875190743681085237133510689126083307009946566321970304025851388046787626318903318321) (6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (987240997715 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 987240997714 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G012082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2086752625491 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2086752625490 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-112270630061 : Int) * 1 < (0 : Int) * 2086752625491 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112270630060 rfl
  have hBridge16 : q11EdgeS004G012082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G012082P06LogY) = N3.frac (112270630061) (2086752625491) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-112270630061) (2086752625491))
  have hInt18 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-112270630061 : Int) * (67042078549657180021758646626608469000659640791383981882473143257272372481503262882823398382871109264161542511635352915440908 : Int) * (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 : Int) = (-7526856399369064676595344946043985022262644896262616306128268646405083078786649392281898151038147947241390464666937495298643996773935388 : Int) * 2086752625491 * 66977341603516739876344856047890160295180300303428975334420147700334419079546277910458947720237248332795220459832963343963265 := rfl
  have hBridge22 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0) = N3.frac (-7526856399369064676595344946043985022262644896262616306128268646405083078786649392281898151038147947241390464666937495298643996773935388) (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7526856399369064676595344946043985022262644896262616306128268646405083078786649392281898151038147947241390464666937495298643996773935388 : Int) * (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 : Int) = (-15053712798738129353190689892087970044525289792525232612256537292810166157573298784563796302076295894482780929333874990597287993547870776 : Int) * 1 * 139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) = N3.frac (-15053712798738129353190689892087970044525289792525232612256537292810166157573298784563796302076295894482780929333874990597287993547870776) (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14227303355757935732418060511445497090904004485966089613655944195725272072161238557040871130801922432315016814896673236041075930799630057668318916911142159923171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (112270630061 : Int) * (4010457504828653771346910104471234744889420217430875190743681085237133510689126083307009946566321970304025851388046787626318903318321 : Int) * (14227303355757935732418060511445497090904004485966089613655944195725272072161238557040871130801922432315016814896673236041075930799630057668318916911142159923171 : Int) = (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581 : Int) * 2086752625491 * 6817915636938680814972578856247496452765446372762202920257355642180591698956443403469185725691157207002750805816440552164252636168114087461504882481 := rfl
  have hBridge32 : ((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) = N3.frac (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581) (14227303355757935732418060511445497090904004485966089613655944195725272072161238557040871130801922432315016814896673236041075930799630057668318916911142159923171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2086752625491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-112270630061 : Int) * (-112270630061 : Int) * (4354536519993581702991081 : Int) = (12604694374293916863721 : Int) * 2086752625491 * 2086752625491 := rfl
  have hBridge37 : (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) = N3.frac (12604694374293916863721) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G012082P06LogY ^ 2) = (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogY) := pow_two q11EdgeS004G012082P06LogY
  have hBridge39 : (q11EdgeS004G012082P06LogY ^ 2) = N3.frac (12604694374293916863721) (4354536519993581702991081) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4354536519993581702991081 - (12604694374293916863721 : Int) * 1) * (4354536519993581702991081 : Int) = (4341931825619287786127360 : Int) * 1 * 4354536519993581702991081 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2)) = N3.frac (4341931825619287786127360) (4354536519993581702991081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14227303355757935732418060511445497090904004485966089613655944195725272072161238557040871130801922432315016814896673236041075930799630057668318916911142159923171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4354536519993581702991081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14186120830419978677210497005095803003734423758446724350419758354479141308263669336455990210896269405083510494661291111643622323024829758196951693363391506677760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4341931825619287786127360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581 : Int) * 4354536519993581702991081 * (14186120830419978677210497005095803003734423758446724350419758354479141308263669336455990210896269405083510494661291111643622323024829758196951693363391506677760 : Int) = (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581 : Int) * 14227303355757935732418060511445497090904004485966089613655944195725272072161238557040871130801922432315016814896673236041075930799630057668318916911142159923171 * (4341931825619287786127360 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))) = N3.frac (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581) (14186120830419978677210497005095803003734423758446724350419758354479141308263669336455990210896269405083510494661291111643622323024829758196951693363391506677760) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14186120830419978677210497005095803003734423758446724350419758354479141308263669336455990210896269405083510494661291111643622323024829758196951693363391506677760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581 : Int) * (7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880 : Int) = (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581 : Int) * 1 * 14186120830419978677210497005095803003734423758446724350419758354479141308263669336455990210896269405083510494661291111643622323024829758196951693363391506677760 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2)))) = N3.frac (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581) (7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS004G012082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G012082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS004G012082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G012082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((246810249429 : Int) * 1099511627776 - (987240997715 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G012082P06LogUp - q11EdgeS004G012082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (987240997715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (987240997715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (987240997715 : Int) = (1 : Int) * 1099511627776 * (987240997715 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G012082P06LogUp - q11EdgeS004G012082P06LogDown) / q11EdgeS004G012082P06LogDown) = N3.frac (1) (987240997715) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-15053712798738129353190689892087970044525289792525232612256537292810166157573298784563796302076295894482780929333874990597287993547870776 : Int) * 7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880 - (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581 : Int) * 139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115) * (78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680 : Int) = (-8403710746445167200899880769370288001317031269134281501147736610338045984402075731876820025820833303378613333882144758018443067174358212079795772439331015727423 : Int) * 139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 * 7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) = N3.frac (-8403710746445167200899880769370288001317031269134281501147736610338045984402075731876820025820833303378613333882144758018443067174358212079795772439331015727423) (78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G012082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-8403710746445167200899880769370288001317031269134281501147736610338045984402075731876820025820833303378613333882144758018443067174358212079795772439331015727423 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680) * (7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 : Int) = (4356209980520304030782498874316547180630033939120431704322686470349504282293614465162398357719903068338088853883010107438130034688953947332705963138759058721705895842736701681 : Int) * 78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) + ((q11EdgeS004G012082P06LogK : Rat) * L2.lo)) = N3.frac (4356209980520304030782498874316547180630033939120431704322686470349504282293614465162398357719903068338088853883010107438130034688953947332705963138759058721705895842736701681) (7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11146237795329983246379676218289559502934190095922426275329810135662182456492883050072563737132783103994186817233871587719988968090937667154747759071236183818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-15053712798738129353190689892087970044525289792525232612256537292810166157573298784563796302076295894482780929333874990597287993547870776 : Int) * 7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880 + (450256590899978908755541426034512858059369807583955972379446630594021224838645063674347181198994911129419914060167964250953881901662442314647581 : Int) * 139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115) * (11146237795329983246379676218289559502934190095922426275329810135662182456492883050072563737132783103994186817233871587719988968090937667154747759071236183818240 : Int) = (-1200530106635022470750697281404899339915094072835914885001709966186664805225171809058553367947061781105803850856299987254333391925592098727770562266514299068663 : Int) * 139765143439546140895731523042467242027152335211402238229145122955760854912957479006686946563978186911873788813412596565322106144206588115 * 7093060415209989338605248502547901501867211879223362175209879177239570654131834668227995105448134702541755247330645555821811161512414879098475846681695753338880 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) = N3.frac (-1200530106635022470750697281404899339915094072835914885001709966186664805225171809058553367947061781105803850856299987254333391925592098727770562266514299068663) (11146237795329983246379676218289559502934190095922426275329810135662182456492883050072563737132783103994186817233871587719988968090937667154747759071236183818240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11146237795329983246379676218289559502934190095922426275329810135662182456492883050072563737132783103994186817233871587719988968090937667154747759071236183818240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (987240997715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1200530106635022470750697281404899339915094072835914885001709966186664805225171809058553367947061781105803850856299987254333391925592098727770562266514299068663 : Int) * 987240997715 + (1 : Int) * 11146237795329983246379676218289559502934190095922426275329810135662182456492883050072563737132783103994186817233871587719988968090937667154747759071236183818240) * (78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680 : Int) = (-8403710746366125260779106481637591191616156265090953646514605404205090561808535089798596707010447244320701408693603696277217532489466927622201985567707440375489 : Int) * 11146237795329983246379676218289559502934190095922426275329810135662182456492883050072563737132783103994186817233871587719988968090937667154747759071236183818240 * 987240997715 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) + ((q11EdgeS004G012082P06LogUp - q11EdgeS004G012082P06LogDown) / q11EdgeS004G012082P06LogDown)) = N3.frac (-8403710746366125260779106481637591191616156265090953646514605404205090561808535089798596707010447244320701408693603696277217532489466927622201985567707440375489) (78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G012082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8403710746366125260779106481637591191616156265090953646514605404205090561808535089798596707010447244320701408693603696277217532489466927622201985567707440375489 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680) * (7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 : Int) = (4356209980527842057611150107255314298361655942444115898043854085935252230608362210011399154610718444658777089294508229030573962683255589328291758507741387043355183477919907599 : Int) * 78023664567309882724657733528026916520539330671456983927308670949635277195450181350507946159929481727959307720637101114039922776636563670083234313498653286727680 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) + ((q11EdgeS004G012082P06LogUp - q11EdgeS004G012082P06LogDown) / q11EdgeS004G012082P06LogDown)) + ((q11EdgeS004G012082P06LogK : Rat) * L2.hi)) = N3.frac (4356209980527842057611150107255314298361655942444115898043854085935252230608362210011399154610718444658777089294508229030573962683255589328291758507741387043355183477919907599) (7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (643698061732 : Int) * 7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 ≤ (4356209980520304030782498874316547180630033939120431704322686470349504282293614465162398357719903068338088853883010107438130034688953947332705963138759058721705895842736701681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4122432021851439692309643670812080325590670935888480131940768451616887217647834245812855876142468246710135827542676619180407455414129908518655659758564345583742171853625491456 rfl
  have hInt115 : (4356209980520304030782498874316547180630033939120431704322686470349504282293614465162398357719903068338088853883010107438130034688953947332705963138759058721705895842736701681 : Int) * 1099511627776 < ((643698061732 : Int)+1) * 7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3318484475122540517485138350522273743216867160678386163617080569306276882565233891404469921885474575551608454286880905885960912413911518147912554037922822416257828146374508543 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) + ((q11EdgeS004G012082P06LogK : Rat) * L2.lo))) = N3.frac (643698061732) 1099511627776 := root129_rdn_cert (643698061732 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((643698061734 : Int)-1) * 7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 < (4356209980527842057611150107255314298361655942444115898043854085935252230608362210011399154610718444658777089294508229030573962683255589328291758507741387043355183477919907599 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4969663673466935645608043401157267839945222891044737516405273788694332043184751625137104240364452926357776404587515625135972330502227354665489799477151526334858558732001869823 rfl
  have hInt119 : (4356209980527842057611150107255314298361655942444115898043854085935252230608362210011399154610718444658777089294508229030573962683255589328291758507741387043355183477919907599 : Int) * 1099511627776 ≤ (643698061734 : Int) * 7440916496973980209794782021334354068807538096566866295557849020923164100213068137217325798027942822261744281829557525066368367828041426666568213796487168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2471252823507044564186738620177086228862315205522128779152575232228832057028316512080221557663489895903967877242041899930396037325814072001078414319335641665141441267998130176 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) + ((q11EdgeS004G012082P06LogUp - q11EdgeS004G012082P06LogDown) / q11EdgeS004G012082P06LogDown)) + ((q11EdgeS004G012082P06LogK : Rat) * L2.hi))) = N3.frac (643698061734) 1099511627776 := root129_rup_cert (643698061734 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G012082P06LogPositive.lo = N3.frac (160924515433) (274877906944) := rfl
  have hBridge122 : q11EdgeS004G012082P06LogPositive.hi = N3.frac (321849030867) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (643698061732 : Int) * 274877906944 = (160924515433 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) + ((q11EdgeS004G012082P06LogK : Rat) * L2.lo))) = q11EdgeS004G012082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (643698061734 : Int) * 549755813888 = (321849030867 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G012082P06LogY * q11EdgeS004G012082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS004G012082P06LogY) * q11EdgeS004G012082P06LogP6) / ((1 : Rat) - (q11EdgeS004G012082P06LogY ^ 2))))) + ((q11EdgeS004G012082P06LogUp - q11EdgeS004G012082P06LogDown) / q11EdgeS004G012082P06LogDown)) + ((q11EdgeS004G012082P06LogK : Rat) * L2.hi))) = q11EdgeS004G012082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G012082P06LogValue : QI := ⟨((160924515433 : Rat) / 274877906944), ((321849030867 : Rat) / 549755813888)⟩
theorem q11EdgeS004G012082P06LogValue_exact : logI q11EdgeS004G012082P06LogArgument = q11EdgeS004G012082P06LogValue := by
  refine q11LogI082_exact q11EdgeS004G012082P06LogArgument q11EdgeS004G012082P06LogK q11EdgeS004G012082P06LogPositive q11EdgeS004G012082P06LogValue q11EdgeS004G012082P06LogK_exact q11EdgeS004G012082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P06LogArgument = N3.frac (55453844523010603020346955945394598667702641) (30880072342533258745447043090881716025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (30880072342533258745447043090881716025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30880072342533258745447043090881716024999999 rfl
  have hInt7 : (0 : Int) * 30880072342533258745447043090881716025000000 < (55453844523010603020346955945394598667702641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55453844523010603020346955945394598667702640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G012082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P06LogPositive.lo = N3.frac (160924515433) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G012082P06LogPositive.hi = N3.frac (321849030867) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G012082P06LogValue.lo = N3.frac (160924515433) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G012082P06LogValue.hi = N3.frac (321849030867) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (160924515433 : Int) * 274877906944 = (160924515433 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G012082P06LogPositive.lo = q11EdgeS004G012082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (321849030867 : Int) * 549755813888 = (321849030867 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G012082P06LogPositive.hi = q11EdgeS004G012082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G012082P06AtanMagnitude : Rat := ((6391356882500346164121 : Rat) / 3821570583350000000000)
def q11EdgeS004G012082P06AtanReduced : Rat := ((3821570583350000000000 : Rat) / 6391356882500346164121)
def q11EdgeS004G012082P06AtanRatio : Rat := ((1251784284199653835879 : Rat) / 16604284348350692328242)
def q11EdgeS004G012082P06AtanDown : Rat := ((82891339793 : Rat) / 1099511627776)
def q11EdgeS004G012082P06AtanUp : Rat := ((41445669897 : Rat) / 549755813888)
def q11EdgeS004G012082P06AtanIndex : Nat := 2
theorem q11EdgeS004G012082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G012082P06AtanArgument = q11EdgeS004G012082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS004G012082P06AtanArgument = N3.frac (6391356882500346164121) (3821570583350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (0 : Int) * 3821570583350000000000 ≤ (6391356882500346164121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6391356882500346164121 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G012082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G012082P06AtanMagnitude = N3.frac (6391356882500346164121) (3821570583350000000000) := rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6391356882500346164121 : Int) * 3821570583350000000000 = (6391356882500346164121 : Int) * 3821570583350000000000 := rfl
  have hBridge11 : q11EdgeS004G012082P06AtanArgument = q11EdgeS004G012082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G012082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS004G012082P06AtanMagnitude = q11EdgeS004G012082P06AtanReduced := by
  have hBridge1 : q11EdgeS004G012082P06AtanMagnitude = N3.frac (6391356882500346164121) (3821570583350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt5 : (1 : Int) * 3821570583350000000000 < (6391356882500346164121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2569786299150346164120 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3821570583350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3821570583350000000000 * (6391356882500346164121 : Int) = (3821570583350000000000 : Int) * 1 * (6391356882500346164121 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G012082P06AtanMagnitude) = N3.frac (3821570583350000000000) (6391356882500346164121) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G012082P06AtanReduced = N3.frac (3821570583350000000000) (6391356882500346164121) := rfl
  have hInt14 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3821570583350000000000 : Int) * 6391356882500346164121 = (3821570583350000000000 : Int) * 6391356882500346164121 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G012082P06AtanMagnitude) = q11EdgeS004G012082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G012082P06AtanIndex_exact : atIdx q11EdgeS004G012082P06AtanReduced = q11EdgeS004G012082P06AtanIndex := by
  have hBridge1 : q11EdgeS004G012082P06AtanReduced = N3.frac (3821570583350000000000) (6391356882500346164121) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (6391356882500346164121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6391356882500346164120 rfl
  have hInt12 : (1 : Int) * 6391356882500346164121 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24181207784299653835879 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (6391356882500346164121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6391356882500346164120 rfl
  have hInt24 : (3 : Int) * 6391356882500346164121 ≤ (3821570583350000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11398494019298961507637 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G012082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (6391356882500346164121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6391356882500346164120 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (3821570583350000000000 : Int) * 8 < (5 : Int) * 6391356882500346164121 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1384219745701730820604 rfl
  have hBridge37 : q11EdgeS004G012082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G012082P06AtanIndex]
theorem q11EdgeS004G012082P06AtanRatio_exact : (q11EdgeS004G012082P06AtanReduced - (q11EdgeS004G012082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS004G012082P06AtanReduced * ((q11EdgeS004G012082P06AtanIndex : Rat) / 4)) = q11EdgeS004G012082P06AtanRatio := by
  have hBridge1 : q11EdgeS004G012082P06AtanReduced = N3.frac (3821570583350000000000) (6391356882500346164121) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G012082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G012082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G012082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G012082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12782713765000692328242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3821570583350000000000 : Int) * 2 - (1 : Int) * 6391356882500346164121) * (12782713765000692328242 : Int) = (1251784284199653835879 : Int) * 6391356882500346164121 * 2 := rfl
  have hBridge16 : (q11EdgeS004G012082P06AtanReduced - ((q11EdgeS004G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1251784284199653835879) (12782713765000692328242) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3821570583350000000000 : Int) * (1 : Int) * (6391356882500346164121 : Int) = (1910785291675000000000 : Int) * 6391356882500346164121 * 2 := rfl
  have hBridge22 : (q11EdgeS004G012082P06AtanReduced * ((q11EdgeS004G012082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (1910785291675000000000) (6391356882500346164121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 6391356882500346164121 + (1910785291675000000000 : Int) * 1) * (6391356882500346164121 : Int) = (8302142174175346164121 : Int) * 1 * 6391356882500346164121 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G012082P06AtanReduced * ((q11EdgeS004G012082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (8302142174175346164121) (6391356882500346164121) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12782713765000692328242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6391356882500346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16604284348350692328242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8302142174175346164121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1251784284199653835879 : Int) * 6391356882500346164121 * (16604284348350692328242 : Int) = (1251784284199653835879 : Int) * 12782713765000692328242 * (8302142174175346164121 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P06AtanReduced - ((q11EdgeS004G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P06AtanReduced * ((q11EdgeS004G012082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1251784284199653835879) (16604284348350692328242) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G012082P06AtanRatio = N3.frac (1251784284199653835879) (16604284348350692328242) := rfl
  have hInt35 : (16604284348350692328242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (16604284348350692328242 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1251784284199653835879 : Int) * 16604284348350692328242 = (1251784284199653835879 : Int) * 16604284348350692328242 := rfl
  have hBridge38 : ((q11EdgeS004G012082P06AtanReduced - ((q11EdgeS004G012082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G012082P06AtanReduced * ((q11EdgeS004G012082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G012082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G012082P06AtanDown_exact : rdn q11EdgeS004G012082P06AtanRatio = q11EdgeS004G012082P06AtanDown := by
  have hBridge1 : q11EdgeS004G012082P06AtanRatio = N3.frac (1251784284199653835879) (16604284348350692328242) := rfl
  have hInt2 : 0 < (16604284348350692328242 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82891339793 : Int) * 16604284348350692328242 ≤ (1251784284199653835879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6047569555935729441198 rfl
  have hInt4 : (1251784284199653835879 : Int) * 1099511627776 < ((82891339793 : Int)+1) * 16604284348350692328242 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10556714792414962887043 rfl
  have hBridge5 : (rdn q11EdgeS004G012082P06AtanRatio) = N3.frac (82891339793) 1099511627776 := root129_rdn_cert (82891339793 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82891339793 : Int) * 1099511627776 = (82891339793 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G012082P06AtanRatio) = q11EdgeS004G012082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G012082P06AtanUp_exact : rup q11EdgeS004G012082P06AtanRatio = q11EdgeS004G012082P06AtanUp := by
  have hBridge1 : q11EdgeS004G012082P06AtanRatio = N3.frac (1251784284199653835879) (16604284348350692328242) := rfl
  have hInt2 : 0 < (16604284348350692328242 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82891339794 : Int)-1) * 16604284348350692328242 < (1251784284199653835879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6047569555935729441197 rfl
  have hInt4 : (1251784284199653835879 : Int) * 1099511627776 ≤ (82891339794 : Int) * 16604284348350692328242 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10556714792414962887044 rfl
  have hBridge5 : (rup q11EdgeS004G012082P06AtanRatio) = N3.frac (82891339794) 1099511627776 := root129_rup_cert (82891339794 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G012082P06AtanUp = N3.frac (41445669897) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82891339794 : Int) * 549755813888 = (41445669897 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G012082P06AtanRatio) = q11EdgeS004G012082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G012082P06AtanH0 : Rat := ((8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G012082P06AtanH1 : Rat := ((2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G012082P06AtanH2 : Rat := ((1219476126768644255788118358609970185268074820027895920770603233590925026213 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G012082P06AtanH3 : Rat := ((144052035987682925542565802292526406346587443325439 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G012082P06AtanH4 : Rat := ((13236345247846813654222295 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G012082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G012082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G012082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G012082P06AtanP1 : Rat := ((6870974212678585282849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G012082P06AtanP2 : Rat := ((47210286631294104902656887766075257333556801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G012082P06AtanP3 : Rat := ((324380662016786352680857319675157083386472888152527915345792606049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G012082P06AtanP4 : Rat := ((2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G012082P06AtanP5 : Rat := ((15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G012082P06AtanP6 : Rat := ((105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G012082P06AtanH6_exact : hsum (-q11EdgeS004G012082P06AtanDown ^ 2) 6 0 = q11EdgeS004G012082P06AtanH6 := by
  have hBridge1 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge8 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (-6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G012082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G012082P06AtanH5_exact : hsum (-q11EdgeS004G012082P06AtanDown ^ 2) 5 1 = q11EdgeS004G012082P06AtanH5 := by
  have hBridge1 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge8 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (-6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6870974212678585282849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH6)) = q11EdgeS004G012082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P06AtanDown ^ 2) 5 0 q11EdgeS004G012082P06AtanH6 q11EdgeS004G012082P06AtanH5 q11EdgeS004G012082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a94a623e0cd21e16 : q11EdgeS004G012082P06AtanH4 = N3.frac (13236345247846813654222295) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanH4_exact : hsum (-q11EdgeS004G012082P06AtanDown ^ 2) 4 2 = q11EdgeS004G012082P06AtanH4 := by
  have hBridge1 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge8 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (-6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P06AtanH4 = N3.frac (13236345247846813654222295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a94a623e0cd21e16
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6870974212678585282849 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6870974212678585282849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH5) = N3.frac (-6870974212678585282849) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6870974212678585282849 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236345247846813654222295 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH5)) = N3.frac (13236345247846813654222295) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236345247846813654222295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236345247846813654222295 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH5)) = q11EdgeS004G012082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P06AtanDown ^ 2) 4 1 q11EdgeS004G012082P06AtanH5 q11EdgeS004G012082P06AtanH4 q11EdgeS004G012082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75e68f3a405924e9 : q11EdgeS004G012082P06AtanH3 = N3.frac (144052035987682925542565802292526406346587443325439) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanH3_exact : hsum (-q11EdgeS004G012082P06AtanDown ^ 2) 3 3 = q11EdgeS004G012082P06AtanH3 := by
  have hBridge1 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge8 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (-6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P06AtanH3 = N3.frac (144052035987682925542565802292526406346587443325439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75e68f3a405924e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P06AtanH4 = N3.frac (13236345247846813654222295) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a94a623e0cd21e16
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6870974212678585282849 : Int) * (13236345247846813654222295 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-90946586868066194228428020912230371335696918455 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH4) = N3.frac (-90946586868066194228428020912230371335696918455) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-90946586868066194228428020912230371335696918455 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144052035987682925542565802292526406346587443325439 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH4)) = N3.frac (144052035987682925542565802292526406346587443325439) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144052035987682925542565802292526406346587443325439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144052035987682925542565802292526406346587443325439 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH4)) = q11EdgeS004G012082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P06AtanDown ^ 2) 3 2 q11EdgeS004G012082P06AtanH4 q11EdgeS004G012082P06AtanH3 q11EdgeS004G012082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bcc7d1e604bc545b : q11EdgeS004G012082P06AtanH2 = N3.frac (1219476126768644255788118358609970185268074820027895920770603233590925026213) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanH2_exact : hsum (-q11EdgeS004G012082P06AtanDown ^ 2) 2 4 = q11EdgeS004G012082P06AtanH2 := by
  have hBridge1 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge8 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (-6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P06AtanH2 = N3.frac (1219476126768644255788118358609970185268074820027895920770603233590925026213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcc7d1e604bc545b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P06AtanH3 = N3.frac (144052035987682925542565802292526406346587443325439) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75e68f3a405924e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6870974212678585282849 : Int) * (144052035987682925542565802292526406346587443325439 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-989777824555216922621361880974469240074304101381603441533972780972095711 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH3) = N3.frac (-989777824555216922621361880974469240074304101381603441533972780972095711) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-989777824555216922621361880974469240074304101381603441533972780972095711 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219476126768644255788118358609970185268074820027895920770603233590925026213 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH3)) = N3.frac (1219476126768644255788118358609970185268074820027895920770603233590925026213) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219476126768644255788118358609970185268074820027895920770603233590925026213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219476126768644255788118358609970185268074820027895920770603233590925026213 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH3)) = q11EdgeS004G012082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P06AtanDown ^ 2) 2 3 q11EdgeS004G012082P06AtanH3 q11EdgeS004G012082P06AtanH2 q11EdgeS004G012082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_90f8df1261ae44d0 : q11EdgeS004G012082P06AtanH1 = N3.frac (2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanH1_exact : hsum (-q11EdgeS004G012082P06AtanDown ^ 2) 1 5 = q11EdgeS004G012082P06AtanH1 := by
  have hBridge1 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge8 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (-6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P06AtanH1 = N3.frac (2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_90f8df1261ae44d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P06AtanH2 = N3.frac (1219476126768644255788118358609970185268074820027895920770603233590925026213) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bcc7d1e604bc545b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6870974212678585282849 : Int) * (1219476126768644255788118358609970185268074820027895920770603233590925026213 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-8378989020004516124132996420711112710856640627939807476873134509153511101645598896028301344320837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH2) = N3.frac (-8378989020004516124132996420711112710856640627939807476873134509153511101645598896028301344320837) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-8378989020004516124132996420711112710856640627939807476873134509153511101645598896028301344320837 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH2)) = N3.frac (2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH2)) = q11EdgeS004G012082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P06AtanDown ^ 2) 1 4 q11EdgeS004G012082P06AtanH2 q11EdgeS004G012082P06AtanH1 q11EdgeS004G012082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fa9eced52d6181e2 : q11EdgeS004G012082P06AtanH0 = N3.frac (8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanH0_exact : hsum (-q11EdgeS004G012082P06AtanDown ^ 2) 0 6 = q11EdgeS004G012082P06AtanH0 := by
  have hBridge1 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge8 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (-6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G012082P06AtanH0 = N3.frac (8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa9eced52d6181e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G012082P06AtanH1 = N3.frac (2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_90f8df1261ae44d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-6870974212678585282849 : Int) * (2458686037468646629042117074205121579655267082693994141811959922525510272174994236380492909067424443 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-16893568360519964906861665263486056164869298724137708332891590668485316833653512063880922436370335863797020968465091278107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH1) = N3.frac (-16893568360519964906861665263486056164869298724137708332891590668485316833653512063880922436370335863797020968465091278107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-16893568360519964906861665263486056164869298724137708332891590668485316833653512063880922436370335863797020968465091278107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH1)) = N3.frac (8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G012082P06AtanDown ^ 2)) * q11EdgeS004G012082P06AtanH1)) = q11EdgeS004G012082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G012082P06AtanDown ^ 2) 0 5 q11EdgeS004G012082P06AtanH1 q11EdgeS004G012082P06AtanH0 q11EdgeS004G012082P06AtanH1_exact hBridge33
theorem q11EdgeS004G012082P06AtanP0_exact : (q11EdgeS004G012082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G012082P06AtanP0 := by
  have hBridge1 : q11EdgeS004G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G012082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_23a5efb35458d3e9 : q11EdgeS004G012082P06AtanP1 = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanP1_exact : (q11EdgeS004G012082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G012082P06AtanP1 := by
  have hBridge1 : q11EdgeS004G012082P06AtanP1 = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23a5efb35458d3e9
  have hBridge2 : q11EdgeS004G012082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge10 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6870974212678585282849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P06AtanP0 * (q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6870974212678585282849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6870974212678585282849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P06AtanP0 * (q11EdgeS004G012082P06AtanDown ^ 2)) = q11EdgeS004G012082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06AtanDown ^ 2) 0 q11EdgeS004G012082P06AtanP0 q11EdgeS004G012082P06AtanP1 q11EdgeS004G012082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c8a7370049ad6fc : q11EdgeS004G012082P06AtanP2 = N3.frac (47210286631294104902656887766075257333556801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanP2_exact : (q11EdgeS004G012082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G012082P06AtanP2 := by
  have hBridge1 : q11EdgeS004G012082P06AtanP2 = N3.frac (47210286631294104902656887766075257333556801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c8a7370049ad6fc
  have hBridge2 : q11EdgeS004G012082P06AtanP1 = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_23a5efb35458d3e9
  have hBridge3 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge10 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6870974212678585282849 : Int) * (6870974212678585282849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47210286631294104902656887766075257333556801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P06AtanP1 * (q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (47210286631294104902656887766075257333556801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47210286631294104902656887766075257333556801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47210286631294104902656887766075257333556801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P06AtanP1 * (q11EdgeS004G012082P06AtanDown ^ 2)) = q11EdgeS004G012082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06AtanDown ^ 2) 1 q11EdgeS004G012082P06AtanP1 q11EdgeS004G012082P06AtanP2 q11EdgeS004G012082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_90785430179c97d7 : q11EdgeS004G012082P06AtanP3 = N3.frac (324380662016786352680857319675157083386472888152527915345792606049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanP3_exact : (q11EdgeS004G012082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G012082P06AtanP3 := by
  have hBridge1 : q11EdgeS004G012082P06AtanP3 = N3.frac (324380662016786352680857319675157083386472888152527915345792606049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90785430179c97d7
  have hBridge2 : q11EdgeS004G012082P06AtanP2 = N3.frac (47210286631294104902656887766075257333556801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8c8a7370049ad6fc
  have hBridge3 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge10 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47210286631294104902656887766075257333556801 : Int) * (6870974212678585282849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (324380662016786352680857319675157083386472888152527915345792606049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P06AtanP2 * (q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (324380662016786352680857319675157083386472888152527915345792606049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324380662016786352680857319675157083386472888152527915345792606049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (324380662016786352680857319675157083386472888152527915345792606049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P06AtanP2 * (q11EdgeS004G012082P06AtanDown ^ 2)) = q11EdgeS004G012082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06AtanDown ^ 2) 2 q11EdgeS004G012082P06AtanP2 q11EdgeS004G012082P06AtanP3 q11EdgeS004G012082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e4b5203b371853d6 : q11EdgeS004G012082P06AtanP4 = N3.frac (2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanP4_exact : (q11EdgeS004G012082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G012082P06AtanP4 := by
  have hBridge1 : q11EdgeS004G012082P06AtanP4 = N3.frac (2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4b5203b371853d6
  have hBridge2 : q11EdgeS004G012082P06AtanP3 = N3.frac (324380662016786352680857319675157083386472888152527915345792606049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_90785430179c97d7
  have hBridge3 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge10 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324380662016786352680857319675157083386472888152527915345792606049 : Int) * (6870974212678585282849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P06AtanP3 * (q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P06AtanP3 * (q11EdgeS004G012082P06AtanDown ^ 2)) = q11EdgeS004G012082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06AtanDown ^ 2) 3 q11EdgeS004G012082P06AtanP3 q11EdgeS004G012082P06AtanP4 q11EdgeS004G012082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ab3981fb4ef31ba8 : q11EdgeS004G012082P06AtanP5 = N3.frac (15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanP5_exact : (q11EdgeS004G012082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G012082P06AtanP5 := by
  have hBridge1 : q11EdgeS004G012082P06AtanP5 = N3.frac (15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab3981fb4ef31ba8
  have hBridge2 : q11EdgeS004G012082P06AtanP4 = N3.frac (2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4b5203b371853d6
  have hBridge3 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge10 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2228811163808946883669114547459387170697167326361495212538513155352247211605853493353601 : Int) * (6870974212678585282849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P06AtanP4 * (q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P06AtanP4 * (q11EdgeS004G012082P06AtanDown ^ 2)) = q11EdgeS004G012082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06AtanDown ^ 2) 4 q11EdgeS004G012082P06AtanP4 q11EdgeS004G012082P06AtanP5 q11EdgeS004G012082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d79a87cdf60e9288 : q11EdgeS004G012082P06AtanP6 = N3.frac (105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanP6_exact : (q11EdgeS004G012082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G012082P06AtanP6 := by
  have hBridge1 : q11EdgeS004G012082P06AtanP6 = N3.frac (105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d79a87cdf60e9288
  have hBridge2 : q11EdgeS004G012082P06AtanP5 = N3.frac (15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ab3981fb4ef31ba8
  have hBridge3 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82891339793 : Int) * (82891339793 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6870974212678585282849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G012082P06AtanDown ^ 2) = (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanDown) := pow_two q11EdgeS004G012082P06AtanDown
  have hBridge10 : (q11EdgeS004G012082P06AtanDown ^ 2) = N3.frac (6870974212678585282849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15314104031461420186578553089718922561296987638446560529795679270071046688023338613398035516628820076157689249 : Int) * (6870974212678585282849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G012082P06AtanP5 * (q11EdgeS004G012082P06AtanDown ^ 2)) = N3.frac (105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G012082P06AtanP5 * (q11EdgeS004G012082P06AtanDown ^ 2)) = q11EdgeS004G012082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G012082P06AtanDown ^ 2) 5 q11EdgeS004G012082P06AtanP5 q11EdgeS004G012082P06AtanP6 q11EdgeS004G012082P06AtanP5_exact hBridge19
def q11EdgeS004G012082P06AtanSeries : QI := ⟨((11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727 : Rat) / (45045 * 2 ^ 520)), ((11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G012082P06AtanShifted : QI := ⟨((7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G012082P06AtanPositive : QI := ⟨((3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651 : Rat) / (859165191650390625 * 2 ^ 520)), ((15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G012082P06AtanValue : QI := ⟨((1134588054397 : Rat) / 1099511627776), ((1134588054399 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_df6567459ff0063b : q11EdgeS004G012082P06AtanSeries.lo = N3.frac (11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a6509e10fb79106f : q11EdgeS004G012082P06AtanSeries.hi = N3.frac (11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanSeries_exact : atser q11EdgeS004G012082P06AtanRatio = q11EdgeS004G012082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G012082P06AtanRatio q11EdgeS004G012082P06AtanDown q11EdgeS004G012082P06AtanUp q11EdgeS004G012082P06AtanH0 q11EdgeS004G012082P06AtanP6 q11EdgeS004G012082P06AtanSeries
    q11EdgeS004G012082P06AtanDown_exact q11EdgeS004G012082P06AtanUp_exact q11EdgeS004G012082P06AtanH0_exact q11EdgeS004G012082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P06AtanDown = N3.frac (82891339793) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G012082P06AtanUp = N3.frac (41445669897) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G012082P06AtanH0 = N3.frac (8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa9eced52d6181e2
  have hBridge7 : q11EdgeS004G012082P06AtanP6 = N3.frac (105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d79a87cdf60e9288
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82891339793 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82891339793 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G012082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (82891339793 : Int) * (8930602259210618298250898265726950088387561273429121763625343079744858693454701227327840226679307250061607469917104973269733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (740269586424360825313938625711847025934084724990421114410239740769332177703923664487726141638488601306705124972685773882151620345385269 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanH0) = N3.frac (740269586424360825313938625711847025934084724990421114410239740769332177703923664487726141638488601306705124972685773882151620345385269) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82891339793 : Int) * (105222813890448580390645725803872285049040669277214341037250085717763745510915615943919541619902729311339874589713242068158911390401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8722060020168773554355491536291885655175383785733709655411280925549530925241684711757323156668162786954374432725926810703422389982707369526993 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanP6) = N3.frac (8722060020168773554355491536291885655175383785733709655411280925549530925241684711757323156668162786954374432725926810703422389982707369526993) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8722060020168773554355491536291885655175383785733709655411280925549530925241684711757323156668162786954374432725926810703422389982707369526993 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8722060020168773554355491536291885655175383785733709655411280925549530925241684711757323156668162786954374432725926810703422389982707369526993 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanP6) / (13 : Rat)) = N3.frac (8722060020168773554355491536291885655175383785733709655411280925549530925241684711757323156668162786954374432725926810703422389982707369526993) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((740269586424360825313938625711847025934084724990421114410239740769332177703923664487726141638488601306705124972685773882151620345385269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8722060020168773554355491536291885655175383785733709655411280925549530925241684711757323156668162786954374432725926810703422389982707369526993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanH0) - ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanP6) / (13 : Rat))) = N3.frac (11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((740269586424360825313938625711847025934084724990421114410239740769332177703923664487726141638488601306705124972685773882151620345385269 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8722060020168773554355491536291885655175383785733709655411280925549530925241684711757323156668162786954374432725926810703422389982707369526993 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11634103214550118926295301891503104090572409354345305808905413443871309717977734813167628597411857324931911147926714956387687402984121073475689921282423129408217 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanH0) + ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanP6) / (13 : Rat))) = N3.frac (11634103214550118926295301891503104090572409354345305808905413443871309717977734813167628597411857324931911147926714956387687402984121073475689921282423129408217) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41445669897 : Int) * 1099511627776 - (82891339793 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G012082P06AtanUp - q11EdgeS004G012082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((11634103214550118926295301891503104090572409354345305808905413443871309717977734813167628597411857324931911147926714956387687402984121073475689921282423129408217 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanH0) + ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P06AtanUp - q11EdgeS004G012082P06AtanDown)) = N3.frac (11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G012082P06AtanSeries.lo = N3.frac (11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df6567459ff0063b
  have hBridge52 : q11EdgeS004G012082P06AtanSeries.hi = N3.frac (11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6509e10fb79106f
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanH0) - ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanP6) / (13 : Rat))) = q11EdgeS004G012082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanH0) + ((q11EdgeS004G012082P06AtanDown * q11EdgeS004G012082P06AtanP6) / (13 : Rat))) + (q11EdgeS004G012082P06AtanUp - q11EdgeS004G012082P06AtanDown)) = q11EdgeS004G012082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ea0f0e395b818c94 : q11EdgeS004G012082P06AtanShifted.lo = N3.frac (7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_81fb9595f8b8dfcc : q11EdgeS004G012082P06AtanShifted.hi = N3.frac (1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanShifted_exact : atanS q11EdgeS004G012082P06AtanReduced = q11EdgeS004G012082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G012082P06AtanReduced q11EdgeS004G012082P06AtanRatio q11EdgeS004G012082P06AtanIndex q11EdgeS004G012082P06AtanSeries q11EdgeS004G012082P06AtanShifted
    q11EdgeS004G012082P06AtanIndex_exact q11EdgeS004G012082P06AtanRatio_exact q11EdgeS004G012082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G012082P06AtanSeries.lo = N3.frac (11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_df6567459ff0063b
  have hBridge9 : q11EdgeS004G012082P06AtanSeries.hi = N3.frac (11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6509e10fb79106f
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11634103214550058482419362121902372407016062851577715443495778309263397717800920754918316672536804846682435437558601362572868612311322898758527341120352307346727 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G012082P06AtanSeries.lo) = N3.frac (7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (11634103214690738089744285761565688137788442530587751412241757069361760443224059683142764939770176513344406143767609360500051164312446527540163462094044970386137 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G012082P06AtanSeries.hi) = N3.frac (1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G012082P06AtanShifted.lo = N3.frac (7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea0f0e395b818c94
  have hBridge21 : q11EdgeS004G012082P06AtanShifted.hi = N3.frac (1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81fb9595f8b8dfcc
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G012082P06AtanSeries.lo) = q11EdgeS004G012082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G012082P06AtanSeries.hi) = q11EdgeS004G012082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G012082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_75ace225607a9d65 : q11EdgeS004G012082P06AtanPositive.lo = N3.frac (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9706a59f5eb1936 : q11EdgeS004G012082P06AtanPositive.hi = N3.frac (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G012082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G012082P06AtanPositive_exact : atanP q11EdgeS004G012082P06AtanMagnitude = q11EdgeS004G012082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G012082P06AtanMagnitude q11EdgeS004G012082P06AtanReduced q11EdgeS004G012082P06AtanShifted q11EdgeS004G012082P06AtanPositive
    q11EdgeS004G012082P06AtanReduced_exact q11EdgeS004G012082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P06AtanMagnitude = N3.frac (6391356882500346164121) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (1 : Int) * 3821570583350000000000 < (6391356882500346164121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2569786299150346164120 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G012082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G012082P06AtanShifted.lo = N3.frac (7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea0f0e395b818c94
  have hBridge24 : q11EdgeS004G012082P06AtanShifted.hi = N3.frac (1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_81fb9595f8b8dfcc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1589198594170275260336358115495540032600909207651127615092063509896032417098517786279489611845302414839139937350323961655506943777010835007201774445711079832074204625101657781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P06AtanShifted.hi) = N3.frac (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7945992970837960048832255966256042659106110489496430669656453106974722296530584676914801626008371913149108781017003947515734076091929188730125731574142530550973259057649913463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P06AtanShifted.lo) = N3.frac (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G012082P06AtanPositive.lo = N3.frac (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75ace225607a9d65
  have hBridge46 : q11EdgeS004G012082P06AtanPositive.hi = N3.frac (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9706a59f5eb1936
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G012082P06AtanShifted.hi) = q11EdgeS004G012082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G012082P06AtanShifted.lo) = q11EdgeS004G012082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G012082P06AtanValue_exact : atanI q11EdgeS004G012082P06AtanArgument = q11EdgeS004G012082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G012082P06AtanArgument q11EdgeS004G012082P06AtanMagnitude q11EdgeS004G012082P06AtanPositive q11EdgeS004G012082P06AtanValue
    q11EdgeS004G012082P06AtanMagnitude_exact q11EdgeS004G012082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P06AtanArgument = N3.frac (6391356882500346164121) (3821570583350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3821570583350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3821570583349999999999 rfl
  have hInt7 : (0 : Int) * 3821570583350000000000 ≤ (6391356882500346164121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6391356882500346164121 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G012082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G012082P06AtanPositive.lo = N3.frac (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_75ace225607a9d65
  have hBridge10 : q11EdgeS004G012082P06AtanPositive.hi = N3.frac (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9706a59f5eb1936
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1134588054397 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1490391785648986972576714281666698247960740179841590016463913330253516168177266617877845916781589665176247948596842675679040011329836726429495873773688533434081172486331826176 rfl
  have hInt13 : (3043076001521824125658235610077539658784977355135257696485492955438491013738422544242231577694675055458195427849246657226538899314935584074218979950011908996622779321327544651 : Int) * 1099511627776 < ((1134588054397 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1458605813004647238118168316205285828271232639438607052381583863264290769003704688616492109394817390000985865133676192293163815092351424172247796731580304965918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G012082P06AtanPositive.lo) = N3.frac (1134588054397) 1099511627776 := root129_rdn_cert (1134588054397 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1134588054399 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7458297025284391347864428900587789686189809758922350386058880675259175323953490617414174464090342672040634274733686164600937327867490443095312350419203003005000089241839992831 rfl
  have hInt17 : (15215380007622536881214437601575696653090694389382295490137128540179899784375254405531749495121039720999926495635259323273925984711065878376283136065027117357555252437127819657 : Int) * 1099511627776 ≤ (1134588054399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7286690967983779705609984088772130694970054337478634958168605292329859361951365915057515666791692603845534793918908175260081804243450309913406002107141188994999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G012082P06AtanPositive.hi) = N3.frac (1134588054399) 1099511627776 := root129_rup_cert (1134588054399 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G012082P06AtanValue.lo = N3.frac (1134588054397) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G012082P06AtanValue.hi = N3.frac (1134588054399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1134588054397 : Int) * 1099511627776 = (1134588054397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G012082P06AtanPositive.lo) = q11EdgeS004G012082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1134588054399 : Int) * 1099511627776 = (1134588054399 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G012082P06AtanPositive.hi) = q11EdgeS004G012082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G012082P06 : EV := ⟨⟨((-3567643697 : Rat) / 34359738368), ((-114164598301 : Rat) / 1099511627776)⟩, ⟨((160924515433 : Rat) / 549755813888), ((321849030867 : Rat) / 1099511627776)⟩, ⟨((1134588054397 : Rat) / 1099511627776), ((1134588054399 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G012082P06AtU_exact : edge q11EdgeS004G012082P06U q11EdgeS004G012082Y = q11EdgeS004G012082P06 := by
  refine q11Edge082_exact q11EdgeS004G012082P06U q11EdgeS004G012082Y q11EdgeS004G012082P06LogArgument q11EdgeS004G012082P06AtanArgument q11EdgeS004G012082P06LogValue q11EdgeS004G012082P06AtanValue q11EdgeS004G012082P06
    q11EdgeS004G012082P06LogArgument_exact q11EdgeS004G012082P06AtanArgument_exact q11EdgeS004G012082P06LogValue_exact q11EdgeS004G012082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G012082P06U = N3.frac (6391356882500346164121) (5556984104937970645000) := rfl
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
  have hInt18 : (0 : Int) * 5556984104937970645000 ≤ (6391356882500346164121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6391356882500346164121 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G012082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1111396820987594129 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1111396820987594128 rfl
  have hInt22 : (0 : Int) * 1111396820987594129 ≤ (764314116670000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 764314116670000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G012082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G012082P06LogValue.lo = N3.frac (160924515433) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G012082P06LogValue.hi = N3.frac (321849030867) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (160924515433 : Int) * (549755813888 : Int) = (160924515433 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.lo) = N3.frac (160924515433) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (321849030867 : Int) * (1099511627776 : Int) = (321849030867 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.hi) = N3.frac (321849030867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G012082P06AtanValue.lo = N3.frac (1134588054397) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G012082P06AtanValue.hi = N3.frac (1134588054399) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((160924515433 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-388831298455 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.lo) - (1 : Rat)) = N3.frac (-388831298455) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (610996863874570650339405463552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6391356882500346164121 : Int) * (-388831298455 : Int) * (610996863874570650339405463552000 : Int) = (-497031919102382093196429392746611 : Int) * 5556984104937970645000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.lo) - (1 : Rat))) = N3.frac (-497031919102382093196429392746611) (610996863874570650339405463552000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (764314116670000000 : Int) * (1134588054397 : Int) * (9546825998040166411553210368 : Int) = (6774856770162320035140546875 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G012082Y * q11EdgeS004G012082P06AtanValue.lo) = N3.frac (6774856770162320035140546875) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (610996863874570650339405463552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (610996863874570650339405463552000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-497031919102382093196429392746611 : Int) * 9546825998040166411553210368 + (6774856770162320035140546875 : Int) * 610996863874570650339405463552000) * (610996863874570650339405463552000 : Int) = (-63441085811993610947434392746611 : Int) * 610996863874570650339405463552000 * 9546825998040166411553210368 := rfl
  have hBridge57 : ((q11EdgeS004G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P06AtanValue.lo)) = N3.frac (-63441085811993610947434392746611) (610996863874570650339405463552000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((321849030867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-777662596909 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.hi) - (1 : Rat)) = N3.frac (-777662596909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5556984104937970645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6391356882500346164121 : Int) * (-777662596909 : Int) * (6109968638745706503394054635520000 : Int) = (-4970319191017429575081793581301989 : Int) * 5556984104937970645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.hi) - (1 : Rat))) = N3.frac (-4970319191017429575081793581301989) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1111396820987594129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (764314116670000000 : Int) * (1134588054399 : Int) * (9546825998040166411553210368 : Int) = (6774856770174262443213515625 : Int) * 1111396820987594129 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G012082Y * q11EdgeS004G012082P06AtanValue.hi) = N3.frac (6774856770174262443213515625) (9546825998040166411553210368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (9546825998040166411553210368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (6109968638745706503394054635520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4970319191017429575081793581301989 : Int) * 9546825998040166411553210368 + (6774856770174262443213515625 : Int) * 6109968638745706503394054635520000) * (6109968638745706503394054635520000 : Int) = (-634410858105901611425143581301989 : Int) * 6109968638745706503394054635520000 * 9546825998040166411553210368 := rfl
  have hBridge77 : ((q11EdgeS004G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P06AtanValue.hi)) = N3.frac (-634410858105901611425143581301989) (6109968638745706503394054635520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (610996863874570650339405463552000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-114164598304 : Int) * 610996863874570650339405463552000 ≤ (-63441085811993610947434392746611 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222133459940623268804644898340864 rfl
  have hInt80 : (-63441085811993610947434392746611 : Int) * 1099511627776 < ((-114164598304 : Int)+1) * 610996863874570650339405463552000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388863403933947381534760565211135 rfl
  have hBridge81 : (rdn ((q11EdgeS004G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P06AtanValue.lo))) = N3.frac (-114164598304) 1099511627776 := root129_rdn_cert (-114164598304 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (6109968638745706503394054635520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-114164598301 : Int)-1) * 6109968638745706503394054635520000 < (-634410858105901611425143581301989 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5432491117010188827313698070593535 rfl
  have hInt84 : (-634410858105901611425143581301989 : Int) * 1099511627776 ≤ (-114164598301 : Int) * 6109968638745706503394054635520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 677477521735517676080356564926464 rfl
  have hBridge85 : (rup ((q11EdgeS004G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P06AtanValue.hi))) = N3.frac (-114164598301) 1099511627776 := root129_rup_cert (-114164598301 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G012082P06.g.lo = N3.frac (-3567643697) (34359738368) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-114164598304 : Int) * 34359738368 = (-3567643697 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P06AtanValue.lo))) = q11EdgeS004G012082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G012082P06.g.hi = N3.frac (-114164598301) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-114164598301 : Int) * 1099511627776 = (-114164598301 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G012082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS004G012082Y * q11EdgeS004G012082P06AtanValue.hi))) = q11EdgeS004G012082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G012082P06.l.lo = N3.frac (160924515433) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (160924515433 : Int) * 549755813888 = (160924515433 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.lo) = q11EdgeS004G012082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G012082P06.l.hi = N3.frac (321849030867) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (321849030867 : Int) * 1099511627776 = (321849030867 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G012082P06LogValue.hi) = q11EdgeS004G012082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G012082P06.a.lo = N3.frac (1134588054397) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1134588054397 : Int) * 1099511627776 = (1134588054397 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G012082P06AtanValue.lo = q11EdgeS004G012082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G012082P06.a.hi = N3.frac (1134588054399) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1134588054399 : Int) * 1099511627776 = (1134588054399 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G012082P06AtanValue.hi = q11EdgeS004G012082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G012082P06_exact : edge (q11EdgeS004G012082X - pinnedEdge 6) q11EdgeS004G012082Y = q11EdgeS004G012082P06 := by
  rw [q11EdgeS004G012082P06U_exact]
  exact q11EdgeS004G012082P06AtU_exact

end Li2Lean.P0.Q11Data
end
