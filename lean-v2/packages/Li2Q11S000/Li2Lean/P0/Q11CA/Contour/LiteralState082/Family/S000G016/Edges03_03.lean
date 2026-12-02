/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082P03U : Rat := ((2226594790651451143959 : Rat) / 1250200218457880361250)
def q11EdgeS000G016082P03LogArgument : Rat := ((4959036818774892549620593590185489742193681 : Rat) / 1563000586232131779114991930218430501562500)
def q11EdgeS000G016082P03AtanArgument : Rat := ((2226594790651451143959 : Rat) / 36227848662500000000)
theorem q11EdgeS000G016082P03U_exact : q11EdgeS000G016082X - pinnedEdge 3 = q11EdgeS000G016082P03U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1250200218457880361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (20 : Int) * 5000800873831521445000) * (1250200218457880361250 : Int) = (2226594790651451143959 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 3) = N3.frac (2226594790651451143959) (1250200218457880361250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P03U = N3.frac (2226594790651451143959) (1250200218457880361250) := rfl
  have hInt9 : (1250200218457880361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1250200218457880361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2226594790651451143959 : Int) * 1250200218457880361250 = (2226594790651451143959 : Int) * 1250200218457880361250 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 3) = q11EdgeS000G016082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P03LogArgument_exact : q11EdgeS000G016082P03U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P03LogArgument := by
  have hBridge1 : q11EdgeS000G016082P03U = N3.frac (2226594790651451143959) (1250200218457880361250) := rfl
  have hInt2 : (1250200218457880361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1250200218457880361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1563000586232131779114991930218430501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2226594790651451143959 : Int) * (2226594790651451143959 : Int) * (1563000586232131779114991930218430501562500 : Int) = (4957724361756179546581687340185489742193681 : Int) * 1250200218457880361250 * 1250200218457880361250 := rfl
  have hBridge6 : (q11EdgeS000G016082P03U * q11EdgeS000G016082P03U) = N3.frac (4957724361756179546581687340185489742193681) (1563000586232131779114991930218430501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03U ^ 2) = (q11EdgeS000G016082P03U * q11EdgeS000G016082P03U) := pow_two q11EdgeS000G016082P03U
  have hBridge8 : (q11EdgeS000G016082P03U ^ 2) = N3.frac (4957724361756179546581687340185489742193681) (1563000586232131779114991930218430501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (1563000586232131779114991930218430501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1563000586232131779114991930218430501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4957724361756179546581687340185489742193681 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 1563000586232131779114991930218430501562500) * (1563000586232131779114991930218430501562500 : Int) = (4959036818774892549620593590185489742193681 : Int) * 1563000586232131779114991930218430501562500 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P03U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (4959036818774892549620593590185489742193681) (1563000586232131779114991930218430501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P03LogArgument = N3.frac (4959036818774892549620593590185489742193681) (1563000586232131779114991930218430501562500) := rfl
  have hInt23 : (1563000586232131779114991930218430501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1563000586232131779114991930218430501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4959036818774892549620593590185489742193681 : Int) * 1563000586232131779114991930218430501562500 = (4959036818774892549620593590185489742193681 : Int) * 1563000586232131779114991930218430501562500 := rfl
  have hBridge26 : ((q11EdgeS000G016082P03U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P03AtanArgument_exact : q11EdgeS000G016082P03U / q11EdgeS000G016082Y = q11EdgeS000G016082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P03U = N3.frac (2226594790651451143959) (1250200218457880361250) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (1250200218457880361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36227848662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2226594790651451143959 : Int) * 1000160174766304289 * (36227848662500000000 : Int) = (2226594790651451143959 : Int) * 1250200218457880361250 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P03U / q11EdgeS000G016082Y) = N3.frac (2226594790651451143959) (36227848662500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P03AtanArgument = N3.frac (2226594790651451143959) (36227848662500000000) := rfl
  have hInt10 : (36227848662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36227848662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2226594790651451143959 : Int) * 36227848662500000000 = (2226594790651451143959 : Int) * 36227848662500000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P03U / q11EdgeS000G016082Y) = q11EdgeS000G016082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P03LogK : Int := 2
def q11EdgeS000G016082P03LogDown : Rat := ((436061788207 : Rat) / 549755813888)
def q11EdgeS000G016082P03LogUp : Rat := ((872123576415 : Rat) / 1099511627776)
def q11EdgeS000G016082P03LogY : Rat := ((-113694025681 : Rat) / 985817602095)
theorem q11EdgeS000G016082P03LogK_exact : logRed q11EdgeS000G016082P03LogArgument = q11EdgeS000G016082P03LogK := by
  have hBridge1 : q11EdgeS000G016082P03LogArgument = N3.frac (4959036818774892549620593590185489742193681) (1563000586232131779114991930218430501562500) := rfl
  have hInt2 : (1563000586232131779114991930218430501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-156641253130907931335092177330916613385779 : Int) * 4959036818774892549620593590185489742193681 + (496986212582164733462865477728915641552441 : Int) * 1563000586232131779114991930218430501562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P03LogArgument.num = (4959036818774892549620593590185489742193681 : Int) ∧ q11EdgeS000G016082P03LogArgument.den = (1563000586232131779114991930218430501562500 : Nat) := N3.canonical hInt2 (-156641253130907931335092177330916613385779) (496986212582164733462865477728915641552441) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4959036818774892549620593590185489742193681 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4959036818774892549620593590185489742193681 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4959036818774892549620593590185489742193681 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1563000586232131779114991930218430501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1563000586232131779114991930218430501562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1563000586232131779114991930218430501562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1563000586232131779114991930218430501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3126001172464263558229983860436861003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4959036818774892549620593590185489742193681 : Int) * 1 * (3126001172464263558229983860436861003125000 : Int) = (4959036818774892549620593590185489742193681 : Int) * 1563000586232131779114991930218430501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P03LogArgument / pow2z (1 : Int)) = N3.frac (4959036818774892549620593590185489742193681) (3126001172464263558229983860436861003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3126001172464263558229983860436861003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3126001172464263558229983860436861003124999 rfl
  have hInt41 : (4 : Int) * 3126001172464263558229983860436861003125000 < (4959036818774892549620593590185489742193681 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2373105766467623415941845328809025214081042 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G016082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4959036818774892549620593590185489742193681 : Int) - (Nat.log2 1563000586232131779114991930218430501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G016082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G016082P03LogDown_exact : rdn (q11EdgeS000G016082P03LogArgument / pow2z q11EdgeS000G016082P03LogK) = q11EdgeS000G016082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogArgument = N3.frac (4959036818774892549620593590185489742193681) (1563000586232131779114991930218430501562500) := rfl
  have hInt10 : (1563000586232131779114991930218430501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959036818774892549620593590185489742193681 : Int) * 1 * (6252002344928527116459967720873722006250000 : Int) = (4959036818774892549620593590185489742193681 : Int) * 1563000586232131779114991930218430501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P03LogArgument / pow2z q11EdgeS000G016082P03LogK) = N3.frac (4959036818774892549620593590185489742193681) (6252002344928527116459967720873722006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252002344928527116459967720873722006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (872123576414 : Int) * 6252002344928527116459967720873722006250000 ≤ (4959036818774892549620593590185489742193681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4517321332387973768812767252759524783783456 rfl
  have hInt18 : (4959036818774892549620593590185489742193681 : Int) * 1099511627776 < ((872123576414 : Int)+1) * 6252002344928527116459967720873722006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734681012540553347647200468114197222466543 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P03LogArgument / pow2z q11EdgeS000G016082P03LogK)) = N3.frac (872123576414) 1099511627776 := root129_rdn_cert (872123576414 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P03LogDown = N3.frac (436061788207) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872123576414 : Int) * 549755813888 = (436061788207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P03LogArgument / pow2z q11EdgeS000G016082P03LogK)) = q11EdgeS000G016082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P03LogUp_exact : rup (q11EdgeS000G016082P03LogArgument / pow2z q11EdgeS000G016082P03LogK) = q11EdgeS000G016082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogArgument = N3.frac (4959036818774892549620593590185489742193681) (1563000586232131779114991930218430501562500) := rfl
  have hInt10 : (1563000586232131779114991930218430501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6252002344928527116459967720873722006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4959036818774892549620593590185489742193681 : Int) * 1 * (6252002344928527116459967720873722006250000 : Int) = (4959036818774892549620593590185489742193681 : Int) * 1563000586232131779114991930218430501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P03LogArgument / pow2z q11EdgeS000G016082P03LogK) = N3.frac (4959036818774892549620593590185489742193681) (6252002344928527116459967720873722006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6252002344928527116459967720873722006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((872123576415 : Int)-1) * 6252002344928527116459967720873722006250000 < (4959036818774892549620593590185489742193681 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4517321332387973768812767252759524783783455 rfl
  have hInt18 : (4959036818774892549620593590185489742193681 : Int) * 1099511627776 ≤ (872123576415 : Int) * 6252002344928527116459967720873722006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1734681012540553347647200468114197222466544 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P03LogArgument / pow2z q11EdgeS000G016082P03LogK)) = N3.frac (872123576415) 1099511627776 := root129_rup_cert (872123576415 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P03LogUp = N3.frac (872123576415) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (872123576415 : Int) * 1099511627776 = (872123576415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P03LogArgument / pow2z q11EdgeS000G016082P03LogK)) = q11EdgeS000G016082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P03LogY_exact : logCoordinate q11EdgeS000G016082P03LogDown = q11EdgeS000G016082P03LogY := by
  have hBridge1 : q11EdgeS000G016082P03LogDown = N3.frac (436061788207) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((436061788207 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-113694025681 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P03LogDown - (1 : Rat)) = N3.frac (-113694025681) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((436061788207 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985817602095 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P03LogDown + (1 : Rat)) = N3.frac (985817602095) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-113694025681 : Int) * 549755813888 * (985817602095 : Int) = (-113694025681 : Int) * 549755813888 * (985817602095 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P03LogDown - (1 : Rat)) / (q11EdgeS000G016082P03LogDown + (1 : Rat))) = N3.frac (-113694025681) (985817602095) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P03LogDown = ((q11EdgeS000G016082P03LogDown - (1 : Rat)) / (q11EdgeS000G016082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P03LogDown = N3.frac (-113694025681) (985817602095) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt23 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-113694025681 : Int) * 985817602095 = (-113694025681 : Int) * 985817602095 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P03LogDown = q11EdgeS000G016082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P03LogH0 : Rat := ((22349707873176442708150122840135556376735766984450271205051654390670012788492140324269587548421759528285782342172360766644 : Rat) / 22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375)
def q11EdgeS000G016082P03LogH1 : Rat := ((7693180593205327510781242529440339837795856264653397866564354647697660862404177269492358668796229 : Rat) / 22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375)
def q11EdgeS000G016082P03LogH2 : Rat := ((4756946073088780402795521699182167209613601896449557530837664302226178464 : Rat) / 23558567573201111814067378071652114815106187986683757385271796688479359375)
def q11EdgeS000G016082P03LogH3 : Rat := ((3499257197148957038292355993780275247808139364349 : Rat) / 24241290937610991709444233157570608810657004899375)
def q11EdgeS000G016082P03LogH4 : Rat := ((400242102736431859996412 : Rat) / 3563399930201231077426425)
def q11EdgeS000G016082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P03LogP1 : Rat := ((12926331475551887513761 : Rat) / 971836344600335748389025)
def q11EdgeS000G016082P03LogP2 : Rat := ((167090045415843437504881199682795297964365121 : Rat) / 944465880686142534134190902243010732882740450625)
def q11EdgeS000G016082P03LogP3 : Rat := ((2159861313310211399630303727678873542653385170814738126003515930081 : Rat) / 917866269085757603145482262531900577211929402078587950075524546304390625)
def q11EdgeS000G016082P03LogP4 : Rat := ((27919083277068622544216339265180540085767191667660899760953016050766306349271960601344641 : Rat) / 892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625)
def q11EdgeS000G016082P03LogP5 : Rat := ((360891324932926474784465959852894096635325019120776081318555476728705302888278231426050131109581515394991104801 : Rat) / 866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625)
def q11EdgeS000G016082P03LogP6 : Rat := ((4665000892734111170922382160167164508106243555808368286663928058071587333411914574551354270181401200915085598110694298176334480666561 : Rat) / 842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625)
theorem q11EdgeS000G016082P03LogH6_exact : hsum (q11EdgeS000G016082P03LogY ^ 2) 6 0 = q11EdgeS000G016082P03LogH6 := by
  have hBridge1 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt2 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge6 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge8 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P03LogH5_exact : hsum (q11EdgeS000G016082P03LogY ^ 2) 5 1 = q11EdgeS000G016082P03LogH5 := by
  have hBridge1 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt2 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge6 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge8 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12926331475551887513761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971836344600335748389025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH6)) = q11EdgeS000G016082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 5 0 q11EdgeS000G016082P03LogH6 q11EdgeS000G016082P03LogH5 q11EdgeS000G016082P03LogH6_exact hBridge32
theorem q11EdgeS000G016082P03LogH4_exact : hsum (q11EdgeS000G016082P03LogY ^ 2) 4 2 = q11EdgeS000G016082P03LogH4 := by
  have hBridge1 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt2 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge6 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge8 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogH4 = N3.frac (400242102736431859996412) (3563399930201231077426425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10690199790603693232279275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12926331475551887513761 : Int) * (1 : Int) * (10690199790603693232279275 : Int) = (12926331475551887513761 : Int) * 971836344600335748389025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH5) = N3.frac (12926331475551887513761) (10690199790603693232279275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10690199790603693232279275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3563399930201231077426425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10690199790603693232279275 + (12926331475551887513761 : Int) * 9) * (3563399930201231077426425 : Int) = (400242102736431859996412 : Int) * 9 * 10690199790603693232279275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH5)) = N3.frac (400242102736431859996412) (3563399930201231077426425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3563399930201231077426425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3563399930201231077426425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (400242102736431859996412 : Int) * 3563399930201231077426425 = (400242102736431859996412 : Int) * 3563399930201231077426425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH5)) = q11EdgeS000G016082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 4 1 q11EdgeS000G016082P03LogH5 q11EdgeS000G016082P03LogH4 q11EdgeS000G016082P03LogH5_exact hBridge32
theorem q11EdgeS000G016082P03LogH3_exact : hsum (q11EdgeS000G016082P03LogY ^ 2) 3 3 = q11EdgeS000G016082P03LogH3 := by
  have hBridge1 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt2 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge6 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge8 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogH3 = N3.frac (3499257197148957038292355993780275247808139364349) (24241290937610991709444233157570608810657004899375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P03LogH4 = N3.frac (400242102736431859996412) (3563399930201231077426425) := rfl
  have hInt19 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3563399930201231077426425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3463041562515855958492033308224372687236714985625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12926331475551887513761 : Int) * (400242102736431859996412 : Int) * (3463041562515855958492033308224372687236714985625 : Int) = (5173662090443011400046097936557508653060625532 : Int) * 971836344600335748389025 * 3563399930201231077426425 := rfl
  have hBridge23 : ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH4) = N3.frac (5173662090443011400046097936557508653060625532) (3463041562515855958492033308224372687236714985625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3463041562515855958492033308224372687236714985625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24241290937610991709444233157570608810657004899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3463041562515855958492033308224372687236714985625 + (5173662090443011400046097936557508653060625532 : Int) * 7) * (24241290937610991709444233157570608810657004899375 : Int) = (3499257197148957038292355993780275247808139364349 : Int) * 7 * 3463041562515855958492033308224372687236714985625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH4)) = N3.frac (3499257197148957038292355993780275247808139364349) (24241290937610991709444233157570608810657004899375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24241290937610991709444233157570608810657004899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24241290937610991709444233157570608810657004899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3499257197148957038292355993780275247808139364349 : Int) * 24241290937610991709444233157570608810657004899375 = (3499257197148957038292355993780275247808139364349 : Int) * 24241290937610991709444233157570608810657004899375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH4)) = q11EdgeS000G016082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 3 2 q11EdgeS000G016082P03LogH4 q11EdgeS000G016082P03LogH3 q11EdgeS000G016082P03LogH4_exact hBridge32
theorem q11EdgeS000G016082P03LogH2_exact : hsum (q11EdgeS000G016082P03LogY ^ 2) 2 4 = q11EdgeS000G016082P03LogH2 := by
  have hBridge1 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt2 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge6 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge8 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogH2 = N3.frac (4756946073088780402795521699182167209613601896449557530837664302226178464) (23558567573201111814067378071652114815106187986683757385271796688479359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P03LogH3 = N3.frac (3499257197148957038292355993780275247808139364349) (24241290937610991709444233157570608810657004899375) := rfl
  have hInt19 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24241290937610991709444233157570608810657004899375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23558567573201111814067378071652114815106187986683757385271796688479359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12926331475551887513761 : Int) * (3499257197148957038292355993780275247808139364349 : Int) * (23558567573201111814067378071652114815106187986683757385271796688479359375 : Int) = (45232558448558039982046084851744246592364299112806053783304964530306589 : Int) * 971836344600335748389025 * 24241290937610991709444233157570608810657004899375 := rfl
  have hBridge23 : ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH3) = N3.frac (45232558448558039982046084851744246592364299112806053783304964530306589) (23558567573201111814067378071652114815106187986683757385271796688479359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23558567573201111814067378071652114815106187986683757385271796688479359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23558567573201111814067378071652114815106187986683757385271796688479359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23558567573201111814067378071652114815106187986683757385271796688479359375 + (45232558448558039982046084851744246592364299112806053783304964530306589 : Int) * 5) * (23558567573201111814067378071652114815106187986683757385271796688479359375 : Int) = (4756946073088780402795521699182167209613601896449557530837664302226178464 : Int) * 5 * 23558567573201111814067378071652114815106187986683757385271796688479359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH3)) = N3.frac (4756946073088780402795521699182167209613601896449557530837664302226178464) (23558567573201111814067378071652114815106187986683757385271796688479359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23558567573201111814067378071652114815106187986683757385271796688479359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23558567573201111814067378071652114815106187986683757385271796688479359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4756946073088780402795521699182167209613601896449557530837664302226178464 : Int) * 23558567573201111814067378071652114815106187986683757385271796688479359375 = (4756946073088780402795521699182167209613601896449557530837664302226178464 : Int) * 23558567573201111814067378071652114815106187986683757385271796688479359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH3)) = q11EdgeS000G016082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 2 3 q11EdgeS000G016082P03LogH3 q11EdgeS000G016082P03LogH2 q11EdgeS000G016082P03LogH3_exact hBridge32
theorem q11EdgeS000G016082P03LogH1_exact : hsum (q11EdgeS000G016082P03LogY ^ 2) 1 5 = q11EdgeS000G016082P03LogH1 := by
  have hBridge1 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt2 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge6 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge8 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogH1 = N3.frac (7693180593205327510781242529440339837795856264653397866564354647697660862404177269492358668796229) (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P03LogH2 = N3.frac (4756946073088780402795521699182167209613601896449557530837664302226178464) (23558567573201111814067378071652114815106187986683757385271796688479359375) := rfl
  have hInt19 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23558567573201111814067378071652114815106187986683757385271796688479359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12926331475551887513761 : Int) * (4756946073088780402795521699182167209613601896449557530837664302226178464 : Int) * (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 : Int) = (61489861752070451731391049335506450364967797190537035948809764064192695887622302929985241843104 : Int) * 971836344600335748389025 * 23558567573201111814067378071652114815106187986683757385271796688479359375 := rfl
  have hBridge23 : ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH2) = N3.frac (61489861752070451731391049335506450364967797190537035948809764064192695887622302929985241843104) (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 + (61489861752070451731391049335506450364967797190537035948809764064192695887622302929985241843104 : Int) * 3) * (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 : Int) = (7693180593205327510781242529440339837795856264653397866564354647697660862404177269492358668796229 : Int) * 3 * 22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH2)) = N3.frac (7693180593205327510781242529440339837795856264653397866564354647697660862404177269492358668796229) (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7693180593205327510781242529440339837795856264653397866564354647697660862404177269492358668796229 : Int) * 22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 = (7693180593205327510781242529440339837795856264653397866564354647697660862404177269492358668796229 : Int) * 22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH2)) = q11EdgeS000G016082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 1 4 q11EdgeS000G016082P03LogH2 q11EdgeS000G016082P03LogH1 q11EdgeS000G016082P03LogH2_exact hBridge32
theorem q11EdgeS000G016082P03LogH0_exact : hsum (q11EdgeS000G016082P03LogY ^ 2) 0 6 = q11EdgeS000G016082P03LogH0 := by
  have hBridge1 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt2 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge6 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge8 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P03LogH0 = N3.frac (22349707873176442708150122840135556376735766984450271205051654390670012788492140324269587548421759528285782342172360766644) (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P03LogH1 = N3.frac (7693180593205327510781242529440339837795856264653397866564354647697660862404177269492358668796229) (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375) := rfl
  have hInt19 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (12926331475551887513761 : Int) * (7693180593205327510781242529440339837795856264653397866564354647697660862404177269492358668796229 : Int) * (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 : Int) = (99444602449054966450793440477618073842324155458225223940436347768575753206994087926286229642810642784317401473542407269 : Int) * 971836344600335748389025 * 22895072194359771177149554440314500162292665402388582491846634650900404499549664899687120280859375 := rfl
  have hBridge23 : ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH1) = N3.frac (99444602449054966450793440477618073842324155458225223940436347768575753206994087926286229642810642784317401473542407269) (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 + (99444602449054966450793440477618073842324155458225223940436347768575753206994087926286229642810642784317401473542407269 : Int) * 1) * (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 : Int) = (22349707873176442708150122840135556376735766984450271205051654390670012788492140324269587548421759528285782342172360766644 : Int) * 1 * 22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH1)) = N3.frac (22349707873176442708150122840135556376735766984450271205051654390670012788492140324269587548421759528285782342172360766644) (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22349707873176442708150122840135556376735766984450271205051654390670012788492140324269587548421759528285782342172360766644 : Int) * 22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 = (22349707873176442708150122840135556376735766984450271205051654390670012788492140324269587548421759528285782342172360766644 : Int) * 22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P03LogY ^ 2) * q11EdgeS000G016082P03LogH1)) = q11EdgeS000G016082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 0 5 q11EdgeS000G016082P03LogH1 q11EdgeS000G016082P03LogH0 q11EdgeS000G016082P03LogH1_exact hBridge32
theorem q11EdgeS000G016082P03LogP0_exact : (q11EdgeS000G016082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P03LogP0 := by
  have hBridge1 : q11EdgeS000G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P03LogP1_exact : (q11EdgeS000G016082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P03LogP1 := by
  have hBridge1 : q11EdgeS000G016082P03LogP1 = N3.frac (12926331475551887513761) (971836344600335748389025) := rfl
  have hBridge2 : q11EdgeS000G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt4 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge8 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge10 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (12926331475551887513761 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 1 * 971836344600335748389025 := rfl
  have hBridge15 : (q11EdgeS000G016082P03LogP0 * (q11EdgeS000G016082P03LogY ^ 2)) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12926331475551887513761 : Int) * 971836344600335748389025 = (12926331475551887513761 : Int) * 971836344600335748389025 := rfl
  have hBridge19 : (q11EdgeS000G016082P03LogP0 * (q11EdgeS000G016082P03LogY ^ 2)) = q11EdgeS000G016082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 0 q11EdgeS000G016082P03LogP0 q11EdgeS000G016082P03LogP1 q11EdgeS000G016082P03LogP0_exact hBridge19
theorem q11EdgeS000G016082P03LogP2_exact : (q11EdgeS000G016082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P03LogP2 := by
  have hBridge1 : q11EdgeS000G016082P03LogP2 = N3.frac (167090045415843437504881199682795297964365121) (944465880686142534134190902243010732882740450625) := rfl
  have hBridge2 : q11EdgeS000G016082P03LogP1 = N3.frac (12926331475551887513761) (971836344600335748389025) := rfl
  have hBridge3 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt4 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge8 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge10 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge9.trans hBridge8
  have hInt11 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (944465880686142534134190902243010732882740450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12926331475551887513761 : Int) * (12926331475551887513761 : Int) * (944465880686142534134190902243010732882740450625 : Int) = (167090045415843437504881199682795297964365121 : Int) * 971836344600335748389025 * 971836344600335748389025 := rfl
  have hBridge15 : (q11EdgeS000G016082P03LogP1 * (q11EdgeS000G016082P03LogY ^ 2)) = N3.frac (167090045415843437504881199682795297964365121) (944465880686142534134190902243010732882740450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (944465880686142534134190902243010732882740450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (944465880686142534134190902243010732882740450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (167090045415843437504881199682795297964365121 : Int) * 944465880686142534134190902243010732882740450625 = (167090045415843437504881199682795297964365121 : Int) * 944465880686142534134190902243010732882740450625 := rfl
  have hBridge19 : (q11EdgeS000G016082P03LogP1 * (q11EdgeS000G016082P03LogY ^ 2)) = q11EdgeS000G016082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 1 q11EdgeS000G016082P03LogP1 q11EdgeS000G016082P03LogP2 q11EdgeS000G016082P03LogP1_exact hBridge19
theorem q11EdgeS000G016082P03LogP3_exact : (q11EdgeS000G016082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P03LogP3 := by
  have hBridge1 : q11EdgeS000G016082P03LogP3 = N3.frac (2159861313310211399630303727678873542653385170814738126003515930081) (917866269085757603145482262531900577211929402078587950075524546304390625) := rfl
  have hBridge2 : q11EdgeS000G016082P03LogP2 = N3.frac (167090045415843437504881199682795297964365121) (944465880686142534134190902243010732882740450625) := rfl
  have hBridge3 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt4 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge8 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge10 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge9.trans hBridge8
  have hInt11 : (944465880686142534134190902243010732882740450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (917866269085757603145482262531900577211929402078587950075524546304390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (167090045415843437504881199682795297964365121 : Int) * (12926331475551887513761 : Int) * (917866269085757603145482262531900577211929402078587950075524546304390625 : Int) = (2159861313310211399630303727678873542653385170814738126003515930081 : Int) * 944465880686142534134190902243010732882740450625 * 971836344600335748389025 := rfl
  have hBridge15 : (q11EdgeS000G016082P03LogP2 * (q11EdgeS000G016082P03LogY ^ 2)) = N3.frac (2159861313310211399630303727678873542653385170814738126003515930081) (917866269085757603145482262531900577211929402078587950075524546304390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (917866269085757603145482262531900577211929402078587950075524546304390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917866269085757603145482262531900577211929402078587950075524546304390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2159861313310211399630303727678873542653385170814738126003515930081 : Int) * 917866269085757603145482262531900577211929402078587950075524546304390625 = (2159861313310211399630303727678873542653385170814738126003515930081 : Int) * 917866269085757603145482262531900577211929402078587950075524546304390625 := rfl
  have hBridge19 : (q11EdgeS000G016082P03LogP2 * (q11EdgeS000G016082P03LogY ^ 2)) = q11EdgeS000G016082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 2 q11EdgeS000G016082P03LogP2 q11EdgeS000G016082P03LogP3 q11EdgeS000G016082P03LogP2_exact hBridge19
theorem q11EdgeS000G016082P03LogP4_exact : (q11EdgeS000G016082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P03LogP4 := by
  have hBridge1 : q11EdgeS000G016082P03LogP4 = N3.frac (27919083277068622544216339265180540085767191667660899760953016050766306349271960601344641) (892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625) := rfl
  have hBridge2 : q11EdgeS000G016082P03LogP3 = N3.frac (2159861313310211399630303727678873542653385170814738126003515930081) (917866269085757603145482262531900577211929402078587950075524546304390625) := rfl
  have hBridge3 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt4 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge8 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge10 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge9.trans hBridge8
  have hInt11 : (917866269085757603145482262531900577211929402078587950075524546304390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2159861313310211399630303727678873542653385170814738126003515930081 : Int) * (12926331475551887513761 : Int) * (892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625 : Int) = (27919083277068622544216339265180540085767191667660899760953016050766306349271960601344641 : Int) * 917866269085757603145482262531900577211929402078587950075524546304390625 * 971836344600335748389025 := rfl
  have hBridge15 : (q11EdgeS000G016082P03LogP3 * (q11EdgeS000G016082P03LogY ^ 2)) = N3.frac (27919083277068622544216339265180540085767191667660899760953016050766306349271960601344641) (892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27919083277068622544216339265180540085767191667660899760953016050766306349271960601344641 : Int) * 892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625 = (27919083277068622544216339265180540085767191667660899760953016050766306349271960601344641 : Int) * 892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625 := rfl
  have hBridge19 : (q11EdgeS000G016082P03LogP3 * (q11EdgeS000G016082P03LogY ^ 2)) = q11EdgeS000G016082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 3 q11EdgeS000G016082P03LogP3 q11EdgeS000G016082P03LogP4 q11EdgeS000G016082P03LogP3_exact hBridge19
theorem q11EdgeS000G016082P03LogP5_exact : (q11EdgeS000G016082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P03LogP5 := by
  have hBridge1 : q11EdgeS000G016082P03LogP5 = N3.frac (360891324932926474784465959852894096635325019120776081318555476728705302888278231426050131109581515394991104801) (866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625) := rfl
  have hBridge2 : q11EdgeS000G016082P03LogP4 = N3.frac (27919083277068622544216339265180540085767191667660899760953016050766306349271960601344641) (892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625) := rfl
  have hBridge3 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt4 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge8 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge10 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge9.trans hBridge8
  have hInt11 : (892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27919083277068622544216339265180540085767191667660899760953016050766306349271960601344641 : Int) * (12926331475551887513761 : Int) * (866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625 : Int) = (360891324932926474784465959852894096635325019120776081318555476728705302888278231426050131109581515394991104801 : Int) * 892015799780250825083748874297967538790623327365788928253764986398717058424012918169628062890625 * 971836344600335748389025 := rfl
  have hBridge15 : (q11EdgeS000G016082P03LogP4 * (q11EdgeS000G016082P03LogY ^ 2)) = N3.frac (360891324932926474784465959852894096635325019120776081318555476728705302888278231426050131109581515394991104801) (866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360891324932926474784465959852894096635325019120776081318555476728705302888278231426050131109581515394991104801 : Int) * 866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625 = (360891324932926474784465959852894096635325019120776081318555476728705302888278231426050131109581515394991104801 : Int) * 866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625 := rfl
  have hBridge19 : (q11EdgeS000G016082P03LogP4 * (q11EdgeS000G016082P03LogY ^ 2)) = q11EdgeS000G016082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 4 q11EdgeS000G016082P03LogP4 q11EdgeS000G016082P03LogP5 q11EdgeS000G016082P03LogP4_exact hBridge19
theorem q11EdgeS000G016082P03LogP6_exact : (q11EdgeS000G016082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P03LogP6 := by
  have hBridge1 : q11EdgeS000G016082P03LogP6 = N3.frac (4665000892734111170922382160167164508106243555808368286663928058071587333411914574551354270181401200915085598110694298176334480666561) (842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625) := rfl
  have hBridge2 : q11EdgeS000G016082P03LogP5 = N3.frac (360891324932926474784465959852894096635325019120776081318555476728705302888278231426050131109581515394991104801) (866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625) := rfl
  have hBridge3 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hInt4 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge8 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge10 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge9.trans hBridge8
  have hInt11 : (866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360891324932926474784465959852894096635325019120776081318555476728705302888278231426050131109581515394991104801 : Int) * (12926331475551887513761 : Int) * (842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625 : Int) = (4665000892734111170922382160167164508106243555808368286663928058071587333411914574551354270181401200915085598110694298176334480666561 : Int) * 866893374184183937988285561025633959852991279051638155108229274398757287089031671545842908523855151383173958728525390625 * 971836344600335748389025 := rfl
  have hBridge15 : (q11EdgeS000G016082P03LogP5 * (q11EdgeS000G016082P03LogY ^ 2)) = N3.frac (4665000892734111170922382160167164508106243555808368286663928058071587333411914574551354270181401200915085598110694298176334480666561) (842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4665000892734111170922382160167164508106243555808368286663928058071587333411914574551354270181401200915085598110694298176334480666561 : Int) * 842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625 = (4665000892734111170922382160167164508106243555808368286663928058071587333411914574551354270181401200915085598110694298176334480666561 : Int) * 842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625 := rfl
  have hBridge19 : (q11EdgeS000G016082P03LogP5 * (q11EdgeS000G016082P03LogY ^ 2)) = q11EdgeS000G016082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03LogY ^ 2) 5 q11EdgeS000G016082P03LogP5 q11EdgeS000G016082P03LogP6 q11EdgeS000G016082P03LogP5_exact hBridge19
def q11EdgeS000G016082P03LogPositive : QI := ⟨((158687579949 : Rat) / 137438953472), ((1269500639597 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P03LogPositive_exact : logPos q11EdgeS000G016082P03LogArgument q11EdgeS000G016082P03LogK = q11EdgeS000G016082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P03LogArgument q11EdgeS000G016082P03LogK q11EdgeS000G016082P03LogDown q11EdgeS000G016082P03LogUp q11EdgeS000G016082P03LogY q11EdgeS000G016082P03LogH0 q11EdgeS000G016082P03LogP6 q11EdgeS000G016082P03LogPositive
    q11EdgeS000G016082P03LogDown_exact q11EdgeS000G016082P03LogUp_exact q11EdgeS000G016082P03LogY_exact q11EdgeS000G016082P03LogH0_exact q11EdgeS000G016082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P03LogDown = N3.frac (436061788207) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G016082P03LogUp = N3.frac (872123576415) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082P03LogY = N3.frac (-113694025681) (985817602095) := rfl
  have hBridge7 : q11EdgeS000G016082P03LogH0 = N3.frac (22349707873176442708150122840135556376735766984450271205051654390670012788492140324269587548421759528285782342172360766644) (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375) := rfl
  have hBridge8 : q11EdgeS000G016082P03LogP6 = N3.frac (4665000892734111170922382160167164508106243555808368286663928058071587333411914574551354270181401200915085598110694298176334480666561) (842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (436061788207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 436061788206 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985817602095 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985817602094 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-113694025681 : Int) * 1 < (0 : Int) * 985817602095 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113694025680 rfl
  have hBridge16 : q11EdgeS000G016082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082P03LogY) = N3.frac (113694025681) (985817602095) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-113694025681) (985817602095))
  have hInt18 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-113694025681 : Int) * (22349707873176442708150122840135556376735766984450271205051654390670012788492140324269587548421759528285782342172360766644 : Int) * (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 : Int) = (-2541028260895770368304645254189676604217819602481321062054557611224372840771423823294162154297541358828130183518120714331219784184564 : Int) * 985817602095 * 22250263270727387741699329399657938302893442828992045981111218042901437035285146236343301318778948885501464940698818359375 := rfl
  have hBridge22 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0) = N3.frac (-2541028260895770368304645254189676604217819602481321062054557611224372840771423823294162154297541358828130183518120714331219784184564) (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2541028260895770368304645254189676604217819602481321062054557611224372840771423823294162154297541358828130183518120714331219784184564 : Int) * (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 : Int) = (-5082056521791540736609290508379353208435639204962642124109115222448745681542847646588324308595082717656260367036241428662439568369128 : Int) * 1 * 21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) = N3.frac (-5082056521791540736609290508379353208435639204962642124109115222448745681542847646588324308595082717656260367036241428662439568369128) (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (830530122783247503828236973583000840029680782268028567774386911523434742517054402463511967542584016382074313022827035807723117288323392093020964671630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (113694025681 : Int) * (4665000892734111170922382160167164508106243555808368286663928058071587333411914574551354270181401200915085598110694298176334480666561 : Int) * (830530122783247503828236973583000840029680782268028567774386911523434742517054402463511967542584016382074313022827035807723117288323392093020964671630859375 : Int) = (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041 : Int) * 985817602095 * 842478487925408383482407303528926181817590222937972552650038317150763455720617041863341925361124291908076018804500727530421543612216152587890625 := rfl
  have hBridge32 : ((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) = N3.frac (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041) (830530122783247503828236973583000840029680782268028567774386911523434742517054402463511967542584016382074313022827035807723117288323392093020964671630859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985817602095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-113694025681 : Int) * (-113694025681 : Int) * (971836344600335748389025 : Int) = (12926331475551887513761 : Int) * 985817602095 * 985817602095 := rfl
  have hBridge37 : (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) = N3.frac (12926331475551887513761) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082P03LogY ^ 2) = (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogY) := pow_two q11EdgeS000G016082P03LogY
  have hBridge39 : (q11EdgeS000G016082P03LogY ^ 2) = N3.frac (12926331475551887513761) (971836344600335748389025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 971836344600335748389025 - (12926331475551887513761 : Int) * 1) * (971836344600335748389025 : Int) = (958910013124783860875264 : Int) * 1 * 971836344600335748389025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2)) = N3.frac (958910013124783860875264) (971836344600335748389025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (830530122783247503828236973583000840029680782268028567774386911523434742517054402463511967542584016382074313022827035807723117288323392093020964671630859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (971836344600335748389025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (819483296095630580284593263931212357878103100705141531452544530894723866509580388114425364433642834572619033795410778145783596014323964805591859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (958910013124783860875264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041 : Int) * 971836344600335748389025 * (819483296095630580284593263931212357878103100705141531452544530894723866509580388114425364433642834572619033795410778145783596014323964805591859200000000000 : Int) = (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041 : Int) * 830530122783247503828236973583000840029680782268028567774386911523434742517054402463511967542584016382074313022827035807723117288323392093020964671630859375 * (958910013124783860875264 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))) = N3.frac (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041) (819483296095630580284593263931212357878103100705141531452544530894723866509580388114425364433642834572619033795410778145783596014323964805591859200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (819483296095630580284593263931212357878103100705141531452544530894723866509580388114425364433642834572619033795410778145783596014323964805591859200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041 : Int) * (409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000 : Int) = (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041 : Int) * 1 * 819483296095630580284593263931212357878103100705141531452544530894723866509580388114425364433642834572619033795410778145783596014323964805591859200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2)))) = N3.frac (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041) (409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G016082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G016082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G016082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((872123576415 : Int) * 549755813888 - (436061788207 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G016082P03LogUp - q11EdgeS000G016082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (872123576414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (436061788207 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (872123576414 : Int) = (1 : Int) * 1099511627776 * (436061788207 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082P03LogUp - q11EdgeS000G016082P03LogDown) / q11EdgeS000G016082P03LogDown) = N3.frac (1) (872123576414) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6310021379936355468191368132270335155661393875429589792184592887889373772123768988481075306139049826209166560224662991722533689310294529003057315840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-5082056521791540736609290508379353208435639204962642124109115222448745681542847646588324308595082717656260367036241428662439568369128 : Int) * 409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000 - (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041 : Int) * 21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625) * (6310021379936355468191368132270335155661393875429589792184592887889373772123768988481075306139049826209166560224662991722533689310294529003057315840000000000 : Int) = (-1461970465811773817564278566989739163830889200056948773588042041017013909363371102011065783288728282233983525182060773747553383559484321872224547591647011769 : Int) * 21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 * 409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) = N3.frac (-1461970465811773817564278566989739163830889200056948773588042041017013909363371102011065783288728282233983525182060773747553383559484321872224547591647011769) (6310021379936355468191368132270335155661393875429589792184592887889373772123768988481075306139049826209166560224662991722533689310294529003057315840000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6310021379936355468191368132270335155661393875429589792184592887889373772123768988481075306139049826209166560224662991722533689310294529003057315840000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1461970465811773817564278566989739163830889200056948773588042041017013909363371102011065783288728282233983525182060773747553383559484321872224547591647011769 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6310021379936355468191368132270335155661393875429589792184592887889373772123768988481075306139049826209166560224662991722533689310294529003057315840000000000) * (308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 : Int) = (355741044518552083739124523059950757722536894631047765534613866129126486369263722971658712465705054193778357748248708790600523569854264969125442521783304157472099147 : Int) * 6310021379936355468191368132270335155661393875429589792184592887889373772123768988481075306139049826209166560224662991722533689310294529003057315840000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) + ((q11EdgeS000G016082P03LogK : Rat) * L2.lo)) = N3.frac (355741044518552083739124523059950757722536894631047765534613866129126486369263722971658712465705054193778357748248708790600523569854264969125442521783304157472099147) (308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-5082056521791540736609290508379353208435639204962642124109115222448745681542847646588324308595082717656260367036241428662439568369128 : Int) * 409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000 + (530382731300399961771558297775741856837582987510517380698674606450727509621368524990419861447333240665403982691910522617600443911349784331953041 : Int) * 21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625) * (31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000 : Int) = (-7309852328977190147201131240835875841296981754331756087863590528457473657423443473573638163595116752507028306847831655403212697314311140998774871171114290531 : Int) * 21934701183530925189965330149240324650989867609975911914927042634557793494554428767283367447294714583669626879449420488639024462890625 * 409741648047815290142296631965606178939051550352570765726272265447361933254790194057212682216821417286309516897705389072891798007161982402795929600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) = N3.frac (-7309852328977190147201131240835875841296981754331756087863590528457473657423443473573638163595116752507028306847831655403212697314311140998774871171114290531) (31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (872123576414 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7309852328977190147201131240835875841296981754331756087863590528457473657423443473573638163595116752507028306847831655403212697314311140998774871171114290531 : Int) * 872123576414 + (1 : Int) * 31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000) * (31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000 : Int) = (-7309852328941013958696504878917594748036887036781513235225299498048876518604336887020921558546498387853889694568593779006761703848126072345670538371114290531 : Int) * 31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000 * 872123576414 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) + ((q11EdgeS000G016082P03LogUp - q11EdgeS000G016082P03LogDown) / q11EdgeS000G016082P03LogDown)) = N3.frac (-7309852328941013958696504878917594748036887036781513235225299498048876518604336887020921558546498387853889694568593779006761703848126072345670538371114290531) (31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-7309852328941013958696504878917594748036887036781513235225299498048876518604336887020921558546498387853889694568593779006761703848126072345670538371114290531 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000) * (308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 : Int) = (355741044519703012735100970030951388833859869678176027099765473998174229788544626798937043477603303346130298025622737970220610284224793943077371588972988860636460213 : Int) * 31550106899681777340956840661351675778306969377147948960922964439446868860618844942405376530695249131045832801123314958612668446551472645015286579200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) + ((q11EdgeS000G016082P03LogUp - q11EdgeS000G016082P03LogDown) / q11EdgeS000G016082P03LogDown)) + ((q11EdgeS000G016082P03LogK : Rat) * L2.hi)) = N3.frac (355741044519703012735100970030951388833859869678176027099765473998174229788544626798937043477603303346130298025622737970220610284224793943077371588972988860636460213) (308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1269500639592 : Int) * 308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 ≤ (355741044518552083739124523059950757722536894631047765534613866129126486369263722971658712465705054193778357748248708790600523569854264969125442521783304157472099147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112952224867614526907818208285049599432345167477570607161964322148109258101622312419191162321821005510229541990612449132188514646802708703949556521855966421631107072 rfl
  have hInt115 : (355741044518552083739124523059950757722536894631047765534613866129126486369263722971658712465705054193778357748248708790600523569854264969125442521783304157472099147 : Int) * 1099511627776 < ((1269500639592 : Int)+1) * 308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195154287824590329937463438798462859340183830346139831909549002455864070615358595221486342860749786785139918957857423510513325651551516345027851478144033578368892927 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) + ((q11EdgeS000G016082P03LogK : Rat) * L2.lo))) = N3.frac (1269500639592) 1099511627776 := root129_rdn_cert (1269500639592 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1269500639597 : Int)-1) * 308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 < (355741044519703012735100970030951388833859869678176027099765473998174229788544626798937043477603303346130298025622737970220610284224793943077371588972988860636460213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145985987919455663168540200685031923277254363935670695196246037725354573757004764561266290778431909536207464268536387145193036805442440749059426254309980170289676287 rfl
  have hInt119 : (355741044519703012735100970030951388833859869678176027099765473998174229788544626798937043477603303346130298025622737970220610284224793943077371588972988860636460213 : Int) * 1099511627776 ≤ (1269500639597 : Int) * 308106512692204856845281647083512458772528997823710439071513324603973328716980907640677505182570792295369460948469872642701840298354225048977408000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162120524772749193676741446398480535495274633888039743875267286878618754959976143079411214404138882759161996679933485497508803492911784299917981745690019829710323712 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) + ((q11EdgeS000G016082P03LogUp - q11EdgeS000G016082P03LogDown) / q11EdgeS000G016082P03LogDown)) + ((q11EdgeS000G016082P03LogK : Rat) * L2.hi))) = N3.frac (1269500639597) 1099511627776 := root129_rup_cert (1269500639597 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082P03LogPositive.lo = N3.frac (158687579949) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G016082P03LogPositive.hi = N3.frac (1269500639597) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1269500639592 : Int) * 137438953472 = (158687579949 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) + ((q11EdgeS000G016082P03LogK : Rat) * L2.lo))) = q11EdgeS000G016082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1269500639597 : Int) * 1099511627776 = (1269500639597 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082P03LogY * q11EdgeS000G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P03LogY) * q11EdgeS000G016082P03LogP6) / ((1 : Rat) - (q11EdgeS000G016082P03LogY ^ 2))))) + ((q11EdgeS000G016082P03LogUp - q11EdgeS000G016082P03LogDown) / q11EdgeS000G016082P03LogDown)) + ((q11EdgeS000G016082P03LogK : Rat) * L2.hi))) = q11EdgeS000G016082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082P03LogValue : QI := ⟨((158687579949 : Rat) / 137438953472), ((1269500639597 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P03LogValue_exact : logI q11EdgeS000G016082P03LogArgument = q11EdgeS000G016082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P03LogArgument q11EdgeS000G016082P03LogK q11EdgeS000G016082P03LogPositive q11EdgeS000G016082P03LogValue q11EdgeS000G016082P03LogK_exact q11EdgeS000G016082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P03LogArgument = N3.frac (4959036818774892549620593590185489742193681) (1563000586232131779114991930218430501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1563000586232131779114991930218430501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1563000586232131779114991930218430501562499 rfl
  have hInt7 : (0 : Int) * 1563000586232131779114991930218430501562500 < (4959036818774892549620593590185489742193681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4959036818774892549620593590185489742193680 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P03LogPositive.lo = N3.frac (158687579949) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G016082P03LogPositive.hi = N3.frac (1269500639597) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G016082P03LogValue.lo = N3.frac (158687579949) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G016082P03LogValue.hi = N3.frac (1269500639597) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (158687579949 : Int) * 137438953472 = (158687579949 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G016082P03LogPositive.lo = q11EdgeS000G016082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1269500639597 : Int) * 1099511627776 = (1269500639597 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G016082P03LogPositive.hi = q11EdgeS000G016082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P03AtanMagnitude : Rat := ((2226594790651451143959 : Rat) / 36227848662500000000)
def q11EdgeS000G016082P03AtanReduced : Rat := ((36227848662500000000 : Rat) / 2226594790651451143959)
def q11EdgeS000G016082P03AtanRatio : Rat := ((36227848662500000000 : Rat) / 2226594790651451143959)
def q11EdgeS000G016082P03AtanDown : Rat := ((4472405691 : Rat) / 274877906944)
def q11EdgeS000G016082P03AtanUp : Rat := ((17889622765 : Rat) / 1099511627776)
def q11EdgeS000G016082P03AtanIndex : Nat := 0
theorem q11EdgeS000G016082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P03AtanArgument = q11EdgeS000G016082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P03AtanArgument = N3.frac (2226594790651451143959) (36227848662500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36227848662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36227848662499999999 rfl
  have hInt5 : (0 : Int) * 36227848662500000000 ≤ (2226594790651451143959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226594790651451143959 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P03AtanMagnitude = N3.frac (2226594790651451143959) (36227848662500000000) := rfl
  have hInt8 : (36227848662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36227848662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226594790651451143959 : Int) * 36227848662500000000 = (2226594790651451143959 : Int) * 36227848662500000000 := rfl
  have hBridge11 : q11EdgeS000G016082P03AtanArgument = q11EdgeS000G016082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P03AtanMagnitude = q11EdgeS000G016082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P03AtanMagnitude = N3.frac (2226594790651451143959) (36227848662500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36227848662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36227848662499999999 rfl
  have hInt5 : (1 : Int) * 36227848662500000000 < (2226594790651451143959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2190366941988951143958 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (36227848662500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 36227848662500000000 * (2226594790651451143959 : Int) = (36227848662500000000 : Int) * 1 * (2226594790651451143959 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P03AtanMagnitude) = N3.frac (36227848662500000000) (2226594790651451143959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P03AtanReduced = N3.frac (36227848662500000000) (2226594790651451143959) := rfl
  have hInt14 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (36227848662500000000 : Int) * 2226594790651451143959 = (36227848662500000000 : Int) * 2226594790651451143959 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P03AtanMagnitude) = q11EdgeS000G016082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P03AtanIndex_exact : atIdx q11EdgeS000G016082P03AtanReduced = q11EdgeS000G016082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P03AtanReduced = N3.frac (36227848662500000000) (2226594790651451143959) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2226594790651451143959 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2226594790651451143958 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (36227848662500000000 : Int) * 8 < (1 : Int) * 2226594790651451143959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1936772001351451143958 rfl
  have hBridge13 : q11EdgeS000G016082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P03AtanIndex]
theorem q11EdgeS000G016082P03AtanRatio_exact : (q11EdgeS000G016082P03AtanReduced - (q11EdgeS000G016082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P03AtanReduced * ((q11EdgeS000G016082P03AtanIndex : Rat) / 4)) = q11EdgeS000G016082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P03AtanReduced = N3.frac (36227848662500000000) (2226594790651451143959) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((36227848662500000000 : Int) * 1 - (0 : Int) * 2226594790651451143959) * (2226594790651451143959 : Int) = (36227848662500000000 : Int) * 2226594790651451143959 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P03AtanReduced - ((q11EdgeS000G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (36227848662500000000) (2226594790651451143959) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36227848662500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2226594790651451143959 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P03AtanReduced * ((q11EdgeS000G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P03AtanReduced * ((q11EdgeS000G016082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (36227848662500000000 : Int) * 1 * (2226594790651451143959 : Int) = (36227848662500000000 : Int) * 2226594790651451143959 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P03AtanReduced - ((q11EdgeS000G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P03AtanReduced * ((q11EdgeS000G016082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (36227848662500000000) (2226594790651451143959) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P03AtanRatio = N3.frac (36227848662500000000) (2226594790651451143959) := rfl
  have hInt35 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2226594790651451143959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (36227848662500000000 : Int) * 2226594790651451143959 = (36227848662500000000 : Int) * 2226594790651451143959 := rfl
  have hBridge38 : ((q11EdgeS000G016082P03AtanReduced - ((q11EdgeS000G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P03AtanReduced * ((q11EdgeS000G016082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P03AtanDown_exact : rdn q11EdgeS000G016082P03AtanRatio = q11EdgeS000G016082P03AtanDown := by
  have hBridge1 : q11EdgeS000G016082P03AtanRatio = N3.frac (36227848662500000000) (2226594790651451143959) := rfl
  have hInt2 : 0 < (2226594790651451143959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (17889622764 : Int) * 2226594790651451143959 ≤ (36227848662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 685944674997232517324 rfl
  have hInt4 : (36227848662500000000 : Int) * 1099511627776 < ((17889622764 : Int)+1) * 2226594790651451143959 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1540650115654218626634 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P03AtanRatio) = N3.frac (17889622764) 1099511627776 := root129_rdn_cert (17889622764 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17889622764 : Int) * 274877906944 = (4472405691 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P03AtanRatio) = q11EdgeS000G016082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P03AtanUp_exact : rup q11EdgeS000G016082P03AtanRatio = q11EdgeS000G016082P03AtanUp := by
  have hBridge1 : q11EdgeS000G016082P03AtanRatio = N3.frac (36227848662500000000) (2226594790651451143959) := rfl
  have hInt2 : 0 < (2226594790651451143959 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((17889622765 : Int)-1) * 2226594790651451143959 < (36227848662500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 685944674997232517323 rfl
  have hInt4 : (36227848662500000000 : Int) * 1099511627776 ≤ (17889622765 : Int) * 2226594790651451143959 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1540650115654218626635 rfl
  have hBridge5 : (rup q11EdgeS000G016082P03AtanRatio) = N3.frac (17889622765) 1099511627776 := root129_rup_cert (17889622765 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P03AtanUp = N3.frac (17889622765) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17889622765 : Int) * 1099511627776 = (17889622765 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P03AtanRatio) = q11EdgeS000G016082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P03AtanH0 : Rat := ((948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197 : Rat) / (385 * 2 ^ 380))
def q11EdgeS000G016082P03AtanH1 : Rat := ((12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS000G016082P03AtanH2 : Rat := ((33208374939429042183064821024206706697163925074224234172350778150682437 : Rat) / (385 * 2 ^ 228))
def q11EdgeS000G016082P03AtanH3 : Rat := ((62785970930080612082249309288188032318830528535 : Rat) / (77 * 2 ^ 152))
def q11EdgeS000G016082P03AtanH4 : Rat := ((830956479271073554923167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G016082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P03AtanP1 : Rat := ((20002412664889187481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G016082P03AtanP2 : Rat := ((400096512416519366758039973144367125361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G016082P03AtanP3 : Rat := ((8002895547138181034474809461156405588803689425242958805641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G016082P03AtanP4 : Rat := ((160077219247862035814169465307788533216927925601925314894321977390998689380321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G016082P03AtanP5 : Rat := ((3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G016082P03AtanP6 : Rat := ((64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G016082P03AtanH6_exact : hsum (-q11EdgeS000G016082P03AtanDown ^ 2) 6 0 = q11EdgeS000G016082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge8 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (-20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P03AtanH5_exact : hsum (-q11EdgeS000G016082P03AtanDown ^ 2) 5 1 = q11EdgeS000G016082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge8 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (-20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-20002412664889187481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH6)) = q11EdgeS000G016082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P03AtanDown ^ 2) 5 0 q11EdgeS000G016082P03AtanH6 q11EdgeS000G016082P03AtanH5 q11EdgeS000G016082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c1a47f1d295d71d0 : q11EdgeS000G016082P03AtanH4 = N3.frac (830956479271073554923167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanH4_exact : hsum (-q11EdgeS000G016082P03AtanDown ^ 2) 4 2 = q11EdgeS000G016082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge8 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (-20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P03AtanH4 = N3.frac (830956479271073554923167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c1a47f1d295d71d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20002412664889187481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-20002412664889187481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH5) = N3.frac (-20002412664889187481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-20002412664889187481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830956479271073554923167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH5)) = N3.frac (830956479271073554923167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830956479271073554923167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830956479271073554923167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH5)) = q11EdgeS000G016082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P03AtanDown ^ 2) 4 1 q11EdgeS000G016082P03AtanH5 q11EdgeS000G016082P03AtanH4 q11EdgeS000G016082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_13596a9e75c1ca3d : q11EdgeS000G016082P03AtanH3 = N3.frac (62785970930080612082249309288188032318830528535) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanH3_exact : hsum (-q11EdgeS000G016082P03AtanDown ^ 2) 3 3 = q11EdgeS000G016082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge8 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (-20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P03AtanH3 = N3.frac (62785970930080612082249309288188032318830528535) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_13596a9e75c1ca3d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P03AtanH4 = N3.frac (830956479271073554923167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_c1a47f1d295d71d0
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-20002412664889187481 : Int) * (830956479271073554923167 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-1846792711660383473610481084250526001474703 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH4) = N3.frac (-1846792711660383473610481084250526001474703) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-1846792711660383473610481084250526001474703 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62785970930080612082249309288188032318830528535 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH4)) = N3.frac (62785970930080612082249309288188032318830528535) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62785970930080612082249309288188032318830528535 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62785970930080612082249309288188032318830528535 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH4)) = q11EdgeS000G016082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P03AtanDown ^ 2) 3 2 q11EdgeS000G016082P03AtanH4 q11EdgeS000G016082P03AtanH3 q11EdgeS000G016082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f9562e03e1c9beb3 : q11EdgeS000G016082P03AtanH2 = N3.frac (33208374939429042183064821024206706697163925074224234172350778150682437) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanH2_exact : hsum (-q11EdgeS000G016082P03AtanDown ^ 2) 2 4 = q11EdgeS000G016082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge8 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (-20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P03AtanH2 = N3.frac (33208374939429042183064821024206706697163925074224234172350778150682437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f9562e03e1c9beb3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P03AtanH3 = N3.frac (62785970930080612082249309288188032318830528535) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_13596a9e75c1ca3d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-20002412664889187481 : Int) * (62785970930080612082249309288188032318830528535 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-1255870900109208792988312600295658551407370869150224873773935270335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH3) = N3.frac (-1255870900109208792988312600295658551407370869150224873773935270335) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-1255870900109208792988312600295658551407370869150224873773935270335 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33208374939429042183064821024206706697163925074224234172350778150682437 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH3)) = N3.frac (33208374939429042183064821024206706697163925074224234172350778150682437) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33208374939429042183064821024206706697163925074224234172350778150682437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33208374939429042183064821024206706697163925074224234172350778150682437 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH3)) = q11EdgeS000G016082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P03AtanDown ^ 2) 2 3 q11EdgeS000G016082P03AtanH3 q11EdgeS000G016082P03AtanH2 q11EdgeS000G016082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e9c9e2fbd15bb25f : q11EdgeS000G016082P03AtanH1 = N3.frac (12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanH1_exact : hsum (-q11EdgeS000G016082P03AtanDown ^ 2) 1 5 = q11EdgeS000G016082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge8 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (-20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P03AtanH1 = N3.frac (12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e9c9e2fbd15bb25f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P03AtanH2 = N3.frac (33208374939429042183064821024206706697163925074224234172350778150682437) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f9562e03e1c9beb3
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-20002412664889187481 : Int) * (33208374939429042183064821024206706697163925074224234172350778150682437 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-664247619468824177552420419984487829659315509339966981965552948344331586363377322586971197 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH2) = N3.frac (-664247619468824177552420419984487829659315509339966981965552948344331586363377322586971197) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-664247619468824177552420419984487829659315509339966981965552948344331586363377322586971197 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH2)) = N3.frac (12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH2)) = q11EdgeS000G016082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P03AtanDown ^ 2) 1 4 q11EdgeS000G016082P03AtanH2 q11EdgeS000G016082P03AtanH1 q11EdgeS000G016082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b3025545e55734a5 : q11EdgeS000G016082P03AtanH0 = N3.frac (948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanH0_exact : hsum (-q11EdgeS000G016082P03AtanDown ^ 2) 0 6 = q11EdgeS000G016082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge8 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (-20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P03AtanH0 = N3.frac (948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b3025545e55734a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P03AtanH1 = N3.frac (12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_e9c9e2fbd15bb25f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-20002412664889187481 : Int) * (12546148871362027818880968179341816008588067358454147402972728509177955811783063978121966922569 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-83651082360039003561427456924790152016389998968223387819222194453955665311338263748572580961917127964153483719563 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH1) = N3.frac (-83651082360039003561427456924790152016389998968223387819222194453955665311338263748572580961917127964153483719563) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-83651082360039003561427456924790152016389998968223387819222194453955665311338263748572580961917127964153483719563 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH1)) = N3.frac (948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P03AtanDown ^ 2)) * q11EdgeS000G016082P03AtanH1)) = q11EdgeS000G016082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P03AtanDown ^ 2) 0 5 q11EdgeS000G016082P03AtanH1 q11EdgeS000G016082P03AtanH0 q11EdgeS000G016082P03AtanH1_exact hBridge33
theorem q11EdgeS000G016082P03AtanP0_exact : (q11EdgeS000G016082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d4f3ab01e0326c02 : q11EdgeS000G016082P03AtanP1 = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanP1_exact : (q11EdgeS000G016082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P03AtanP1 = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d4f3ab01e0326c02
  have hBridge2 : q11EdgeS000G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge10 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (20002412664889187481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P03AtanP0 * (q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20002412664889187481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (20002412664889187481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P03AtanP0 * (q11EdgeS000G016082P03AtanDown ^ 2)) = q11EdgeS000G016082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03AtanDown ^ 2) 0 q11EdgeS000G016082P03AtanP0 q11EdgeS000G016082P03AtanP1 q11EdgeS000G016082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e65c6bd44a0db2cb : q11EdgeS000G016082P03AtanP2 = N3.frac (400096512416519366758039973144367125361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanP2_exact : (q11EdgeS000G016082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P03AtanP2 = N3.frac (400096512416519366758039973144367125361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e65c6bd44a0db2cb
  have hBridge2 : q11EdgeS000G016082P03AtanP1 = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_d4f3ab01e0326c02
  have hBridge3 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge10 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20002412664889187481 : Int) * (20002412664889187481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (400096512416519366758039973144367125361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P03AtanP1 * (q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (400096512416519366758039973144367125361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (400096512416519366758039973144367125361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (400096512416519366758039973144367125361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P03AtanP1 * (q11EdgeS000G016082P03AtanDown ^ 2)) = q11EdgeS000G016082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03AtanDown ^ 2) 1 q11EdgeS000G016082P03AtanP1 q11EdgeS000G016082P03AtanP2 q11EdgeS000G016082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_1ea55069d95d8dc5 : q11EdgeS000G016082P03AtanP3 = N3.frac (8002895547138181034474809461156405588803689425242958805641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanP3_exact : (q11EdgeS000G016082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P03AtanP3 = N3.frac (8002895547138181034474809461156405588803689425242958805641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ea55069d95d8dc5
  have hBridge2 : q11EdgeS000G016082P03AtanP2 = N3.frac (400096512416519366758039973144367125361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_e65c6bd44a0db2cb
  have hBridge3 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge10 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (400096512416519366758039973144367125361 : Int) * (20002412664889187481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (8002895547138181034474809461156405588803689425242958805641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P03AtanP2 * (q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (8002895547138181034474809461156405588803689425242958805641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8002895547138181034474809461156405588803689425242958805641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (8002895547138181034474809461156405588803689425242958805641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P03AtanP2 * (q11EdgeS000G016082P03AtanDown ^ 2)) = q11EdgeS000G016082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03AtanDown ^ 2) 2 q11EdgeS000G016082P03AtanP2 q11EdgeS000G016082P03AtanP3 q11EdgeS000G016082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_22e1fea247d90bb0 : q11EdgeS000G016082P03AtanP4 = N3.frac (160077219247862035814169465307788533216927925601925314894321977390998689380321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanP4_exact : (q11EdgeS000G016082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P03AtanP4 = N3.frac (160077219247862035814169465307788533216927925601925314894321977390998689380321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_22e1fea247d90bb0
  have hBridge2 : q11EdgeS000G016082P03AtanP3 = N3.frac (8002895547138181034474809461156405588803689425242958805641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_1ea55069d95d8dc5
  have hBridge3 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge10 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8002895547138181034474809461156405588803689425242958805641 : Int) * (20002412664889187481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (160077219247862035814169465307788533216927925601925314894321977390998689380321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P03AtanP3 * (q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (160077219247862035814169465307788533216927925601925314894321977390998689380321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (160077219247862035814169465307788533216927925601925314894321977390998689380321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (160077219247862035814169465307788533216927925601925314894321977390998689380321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P03AtanP3 * (q11EdgeS000G016082P03AtanDown ^ 2)) = q11EdgeS000G016082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03AtanDown ^ 2) 3 q11EdgeS000G016082P03AtanP3 q11EdgeS000G016082P03AtanP4 q11EdgeS000G016082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a12293cddeb4634b : q11EdgeS000G016082P03AtanP5 = N3.frac (3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanP5_exact : (q11EdgeS000G016082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P03AtanP5 = N3.frac (3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a12293cddeb4634b
  have hBridge2 : q11EdgeS000G016082P03AtanP4 = N3.frac (160077219247862035814169465307788533216927925601925314894321977390998689380321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_22e1fea247d90bb0
  have hBridge3 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge10 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (160077219247862035814169465307788533216927925601925314894321977390998689380321 : Int) * (20002412664889187481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P03AtanP4 * (q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P03AtanP4 * (q11EdgeS000G016082P03AtanDown ^ 2)) = q11EdgeS000G016082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03AtanDown ^ 2) 4 q11EdgeS000G016082P03AtanP4 q11EdgeS000G016082P03AtanP5 q11EdgeS000G016082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_775906293c698f22 : q11EdgeS000G016082P03AtanP6 = N3.frac (64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanP6_exact : (q11EdgeS000G016082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P03AtanP6 = N3.frac (64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_775906293c698f22
  have hBridge2 : q11EdgeS000G016082P03AtanP5 = N3.frac (3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a12293cddeb4634b
  have hBridge3 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4472405691 : Int) * (4472405691 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (20002412664889187481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P03AtanDown ^ 2) = (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanDown) := pow_two q11EdgeS000G016082P03AtanDown
  have hBridge10 : (q11EdgeS000G016082P03AtanDown ^ 2) = N3.frac (20002412664889187481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3201930597643678799442656021775751145616413173767045710148905121760247804347576159469533080961401 : Int) * (20002412664889187481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P03AtanP5 * (q11EdgeS000G016082P03AtanDown ^ 2)) = N3.frac (64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P03AtanP5 * (q11EdgeS000G016082P03AtanDown ^ 2)) = q11EdgeS000G016082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P03AtanDown ^ 2) 5 q11EdgeS000G016082P03AtanP5 q11EdgeS000G016082P03AtanP6 q11EdgeS000G016082P03AtanP5_exact hBridge19
def q11EdgeS000G016082P03AtanSeries : QI := ⟨((320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Rat) / (385 * 2 ^ 494)), ((320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS000G016082P03AtanShifted : QI := ⟨((320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Rat) / (385 * 2 ^ 494)), ((320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS000G016082P03AtanPositive : QI := ⟨((583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789 : Rat) / (7343292236328125 * 2 ^ 494)), ((583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723 : Rat) / (7343292236328125 * 2 ^ 494))⟩
def q11EdgeS000G016082P03AtanValue : QI := ⟨((1709220781801 : Rat) / 1099511627776), ((1709220781803 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dbf54b1c11a6f55f : q11EdgeS000G016082P03AtanSeries.lo = N3.frac (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fc74b76ebef7fae6 : q11EdgeS000G016082P03AtanSeries.hi = N3.frac (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanSeries_exact : atser q11EdgeS000G016082P03AtanRatio = q11EdgeS000G016082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P03AtanRatio q11EdgeS000G016082P03AtanDown q11EdgeS000G016082P03AtanUp q11EdgeS000G016082P03AtanH0 q11EdgeS000G016082P03AtanP6 q11EdgeS000G016082P03AtanSeries
    q11EdgeS000G016082P03AtanDown_exact q11EdgeS000G016082P03AtanUp_exact q11EdgeS000G016082P03AtanH0_exact q11EdgeS000G016082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P03AtanDown = N3.frac (4472405691) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G016082P03AtanUp = N3.frac (17889622765) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082P03AtanH0 = N3.frac (948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b3025545e55734a5
  have hBridge7 : q11EdgeS000G016082P03AtanP6 = N3.frac (64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_775906293c698f22
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (4472405691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4472405691 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (4472405691 : Int) * (948027123018382117041902974952780917032714836196606587059686587845208724461340292073407209177206365478945332533038197 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (4239961900209769277870834950648647829613312666585836094853829252155282926363749231756708592084565176449461045898647477783179127 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanH0) = N3.frac (4239961900209769277870834950648647829613312666585836094853829252155282926363749231756708592084565176449461045898647477783179127) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4472405691 : Int) * (64046337138404125979975706239012663995142512261267910320786467789050803733586144660961474114483633074088501213420881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (286441202705503267690724300625104444672946168193331880994363034135539002106214721220433362361365786086909237464563953762633771 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanP6) = N3.frac (286441202705503267690724300625104444672946168193331880994363034135539002106214721220433362361365786086909237464563953762633771) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (286441202705503267690724300625104444672946168193331880994363034135539002106214721220433362361365786086909237464563953762633771 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (22033938669654097514671100048084957282534320630256298538027925702733769392785747786187181720105060468223787497274150289433367 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanP6) / (13 : Rat)) = N3.frac (22033938669654097514671100048084957282534320630256298538027925702733769392785747786187181720105060468223787497274150289433367) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((4239961900209769277870834950648647829613312666585836094853829252155282926363749231756708592084565176449461045898647477783179127 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (22033938669654097514671100048084957282534320630256298538027925702733769392785747786187181720105060468223787497274150289433367 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanH0) - ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanP6) / (13 : Rat))) = N3.frac (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((4239961900209769277870834950648647829613312666585836094853829252155282926363749231756708592084565176449461045898647477783179127 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (22033938669654097514671100048084957282534320630256298538027925702733769392785747786187181720105060468223787497274150289433367 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (320362463459118492472670856301238001367235047785814666968761759380086213739921467166980729569702298862566987458451327104627173724921577559928019420567 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanH0) + ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanP6) / (13 : Rat))) = N3.frac (320362463459118492472670856301238001367235047785814666968761759380086213739921467166980729569702298862566987458451327104627173724921577559928019420567) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17889622765 : Int) * 274877906944 - (4472405691 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G016082P03AtanUp - q11EdgeS000G016082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((320362463459118492472670856301238001367235047785814666968761759380086213739921467166980729569702298862566987458451327104627173724921577559928019420567 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanH0) + ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P03AtanUp - q11EdgeS000G016082P03AtanDown)) = N3.frac (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P03AtanSeries.lo = N3.frac (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbf54b1c11a6f55f
  have hBridge52 : q11EdgeS000G016082P03AtanSeries.hi = N3.frac (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc74b76ebef7fae6
  have hInt53 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanH0) - ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanP6) / (13 : Rat))) = q11EdgeS000G016082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanH0) + ((q11EdgeS000G016082P03AtanDown * q11EdgeS000G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P03AtanUp - q11EdgeS000G016082P03AtanDown)) = q11EdgeS000G016082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4b3caca1eb171bd7 : q11EdgeS000G016082P03AtanShifted.lo = N3.frac (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_248c00a0cbbe62bf : q11EdgeS000G016082P03AtanShifted.hi = N3.frac (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanShifted_exact : atanS q11EdgeS000G016082P03AtanReduced = q11EdgeS000G016082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P03AtanReduced q11EdgeS000G016082P03AtanRatio q11EdgeS000G016082P03AtanIndex q11EdgeS000G016082P03AtanSeries q11EdgeS000G016082P03AtanShifted
    q11EdgeS000G016082P03AtanIndex_exact q11EdgeS000G016082P03AtanRatio_exact q11EdgeS000G016082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P03AtanSeries.lo = N3.frac (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_dbf54b1c11a6f55f
  have hBridge5 : q11EdgeS000G016082P03AtanSeries.hi = N3.frac (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fc74b76ebef7fae6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P03AtanSeries.lo) = N3.frac (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Int) * 1) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Int) * 1 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P03AtanSeries.hi) = N3.frac (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P03AtanShifted.lo = N3.frac (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4b3caca1eb171bd7
  have hBridge17 : q11EdgeS000G016082P03AtanShifted.hi = N3.frac (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_248c00a0cbbe62bf
  have hInt18 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P03AtanSeries.lo) = q11EdgeS000G016082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P03AtanSeries.hi) = q11EdgeS000G016082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fbd8b40b4dfd8856 : q11EdgeS000G016082P03AtanPositive.lo = N3.frac (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_310b8c91e0c9a063 : q11EdgeS000G016082P03AtanPositive.hi = N3.frac (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P03AtanPositive_exact : atanP q11EdgeS000G016082P03AtanMagnitude = q11EdgeS000G016082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P03AtanMagnitude q11EdgeS000G016082P03AtanReduced q11EdgeS000G016082P03AtanShifted q11EdgeS000G016082P03AtanPositive
    q11EdgeS000G016082P03AtanReduced_exact q11EdgeS000G016082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P03AtanMagnitude = N3.frac (2226594790651451143959) (36227848662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36227848662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36227848662499999999 rfl
  have hInt7 : (1 : Int) * 36227848662500000000 < (2226594790651451143959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2190366941988951143958 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P03AtanShifted.lo = N3.frac (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4b3caca1eb171bd7
  have hBridge24 : q11EdgeS000G016082P03AtanShifted.hi = N3.frac (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_248c00a0cbbe62bf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (320362463477027798639314610084373339993595479512288390096097276385422132247732419226094854400459646352154121713868515637005572349203870144057084544407 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789 : Int) * 100000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P03AtanShifted.hi) = N3.frac (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 494 : Nat) : Int) - (320362463459118492472653890168462367712148751038777641551654207953200916390047185664189624567269853836771623328526846208066641408548676464205155727977 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723 : Int) * 200000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P03AtanShifted.lo) = N3.frac (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P03AtanPositive.lo = N3.frac (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fbd8b40b4dfd8856
  have hBridge46 : q11EdgeS000G016082P03AtanPositive.hi = N3.frac (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_310b8c91e0c9a063
  have hInt47 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P03AtanShifted.hi) = q11EdgeS000G016082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P03AtanShifted.lo) = q11EdgeS000G016082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P03AtanValue_exact : atanI q11EdgeS000G016082P03AtanArgument = q11EdgeS000G016082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P03AtanArgument q11EdgeS000G016082P03AtanMagnitude q11EdgeS000G016082P03AtanPositive q11EdgeS000G016082P03AtanValue
    q11EdgeS000G016082P03AtanMagnitude_exact q11EdgeS000G016082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P03AtanArgument = N3.frac (2226594790651451143959) (36227848662500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36227848662500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36227848662499999999 rfl
  have hInt7 : (0 : Int) * 36227848662500000000 ≤ (2226594790651451143959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226594790651451143959 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P03AtanPositive.lo = N3.frac (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fbd8b40b4dfd8856
  have hBridge10 : q11EdgeS000G016082P03AtanPositive.hi = N3.frac (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_310b8c91e0c9a063
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1709220781801 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) ≤ (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 164267410367385362091945838141368748126799684287160457501639827526723407227049630734521680129773410261706536749512976427218527600962690995429041135823803233299595264 rfl
  have hInt13 : (583857694390719225120133055780540666517595667076750825902942528228352545203245593367787154330270493343808299956630141049909781260486551773936163336592937701367030789 : Int) * 1099511627776 < ((1709220781801 : Int)+1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 211317962092507453246152578568121573033578529752218884086102494178204130099703420436202647895052967518460140901031257889890056972951680830483995664176196766700404735 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P03AtanPositive.lo) = N3.frac (1709220781801) 1099511627776 := root129_rdn_cert (1709220781801 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1709220781803 : Int)-1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) < (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 164267412432543588895932648186083971806921907194362150772821958774987361581615005746459984064630046937403514225615017271398002219414739334893849707574585180236546047 rfl
  have hInt17 : (583857694391060818028326990636841728423751009175433293922327088908233837050071428724364488813954539981562375133461992158570344624261413327904135932017097878367689723 : Int) * 1099511627776 ≤ (1709220781803 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 211317960027349226442165768523406349353456306845017190814920362929940175745138045424264343960196330842763163424929217045710582354499632491019187092425414819763453952 rfl
  have hBridge18 : (rup q11EdgeS000G016082P03AtanPositive.hi) = N3.frac (1709220781803) 1099511627776 := root129_rup_cert (1709220781803 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P03AtanValue.lo = N3.frac (1709220781801) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082P03AtanValue.hi = N3.frac (1709220781803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1709220781801 : Int) * 1099511627776 = (1709220781801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P03AtanPositive.lo) = q11EdgeS000G016082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1709220781803 : Int) * 1099511627776 = (1709220781803 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P03AtanPositive.hi) = q11EdgeS000G016082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P03 : EV := ⟨⟨((-778206323329 : Rat) / 1099511627776), ((-194551580831 : Rat) / 274877906944)⟩, ⟨((158687579949 : Rat) / 274877906944), ((1269500639597 : Rat) / 2199023255552)⟩, ⟨((1709220781801 : Rat) / 1099511627776), ((1709220781803 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082P03AtU_exact : edge q11EdgeS000G016082P03U q11EdgeS000G016082Y = q11EdgeS000G016082P03 := by
  refine q11Edge082_exact q11EdgeS000G016082P03U q11EdgeS000G016082Y q11EdgeS000G016082P03LogArgument q11EdgeS000G016082P03AtanArgument q11EdgeS000G016082P03LogValue q11EdgeS000G016082P03AtanValue q11EdgeS000G016082P03
    q11EdgeS000G016082P03LogArgument_exact q11EdgeS000G016082P03AtanArgument_exact q11EdgeS000G016082P03LogValue_exact q11EdgeS000G016082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P03U = N3.frac (2226594790651451143959) (1250200218457880361250) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (1250200218457880361250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1250200218457880361249 rfl
  have hInt18 : (0 : Int) * 1250200218457880361250 ≤ (2226594790651451143959 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2226594790651451143959 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P03LogValue.lo = N3.frac (158687579949) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G016082P03LogValue.hi = N3.frac (1269500639597) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (158687579949 : Int) * (274877906944 : Int) = (158687579949 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.lo) = N3.frac (158687579949) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1269500639597 : Int) * (2199023255552 : Int) = (1269500639597 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.hi) = N3.frac (1269500639597) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P03AtanValue.lo = N3.frac (1709220781801) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082P03AtanValue.hi = N3.frac (1709220781803) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((158687579949 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116190326995 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.lo) - (1 : Rat)) = N3.frac (-116190326995) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1250200218457880361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (68730483862126741824632520704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2226594790651451143959 : Int) * (-116190326995 : Int) * (68730483862126741824632520704000 : Int) = (-51741755362231135497572605774641 : Int) * 1250200218457880361250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.lo) - (1 : Rat))) = N3.frac (-51741755362231135497572605774641) (68730483862126741824632520704000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1709220781801 : Int) * (8591310482765842728079065088 : Int) = (387008698836791013694765625 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P03AtanValue.lo) = N3.frac (387008698836791013694765625) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (68730483862126741824632520704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (68730483862126741824632520704000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-51741755362231135497572605774641 : Int) * 8591310482765842728079065088 + (387008698836791013694765625 : Int) * 68730483862126741824632520704000) * (68730483862126741824632520704000 : Int) = (-48645685771536807388014480774641 : Int) * 68730483862126741824632520704000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P03AtanValue.lo)) = N3.frac (-48645685771536807388014480774641) (68730483862126741824632520704000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1269500639597 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-929522615955 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.hi) - (1 : Rat)) = N3.frac (-929522615955) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1250200218457880361250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (549843870897013934597060165632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2226594790651451143959 : Int) * (-929522615955 : Int) * (549843870897013934597060165632000 : Int) = (-413934042895622489189929395053169 : Int) * 1250200218457880361250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.hi) - (1 : Rat))) = N3.frac (-413934042895622489189929395053169) (549843870897013934597060165632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1709220781803 : Int) * (8591310482765842728079065088 : Int) = (387008698837243861803046875 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P03AtanValue.hi) = N3.frac (387008698837243861803046875) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (549843870897013934597060165632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (549843870897013934597060165632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-413934042895622489189929395053169 : Int) * 8591310482765842728079065088 + (387008698837243861803046875 : Int) * 549843870897013934597060165632000) * (549843870897013934597060165632000 : Int) = (-389165486170038882034534395053169 : Int) * 549843870897013934597060165632000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P03AtanValue.hi)) = N3.frac (-389165486170038882034534395053169) (549843870897013934597060165632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (68730483862126741824632520704000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-778206323329 : Int) * 68730483862126741824632520704000 ≤ (-48645685771536807388014480774641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26582365663298234400327371587584 rfl
  have hInt80 : (-48645685771536807388014480774641 : Int) * 1099511627776 < ((-778206323329 : Int)+1) * 68730483862126741824632520704000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42148118198828507424305149116415 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P03AtanValue.lo))) = N3.frac (-778206323329) 1099511627776 := root129_rdn_cert (-778206323329 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (549843870897013934597060165632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-778206323324 : Int)-1) * 549843870897013934597060165632000 < (-389165486170038882034534395053169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 493316657068051499124955709177855 rfl
  have hInt84 : (-389165486170038882034534395053169 : Int) * 1099511627776 ≤ (-778206323324 : Int) * 549843870897013934597060165632000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56527213828962435472104456454144 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P03AtanValue.hi))) = N3.frac (-778206323324) 1099511627776 := root129_rup_cert (-778206323324 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P03.g.lo = N3.frac (-778206323329) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-778206323329 : Int) * 1099511627776 = (-778206323329 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P03AtanValue.lo))) = q11EdgeS000G016082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P03.g.hi = N3.frac (-194551580831) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-778206323324 : Int) * 274877906944 = (-194551580831 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P03AtanValue.hi))) = q11EdgeS000G016082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P03.l.lo = N3.frac (158687579949) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (158687579949 : Int) * 274877906944 = (158687579949 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.lo) = q11EdgeS000G016082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P03.l.hi = N3.frac (1269500639597) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1269500639597 : Int) * 2199023255552 = (1269500639597 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P03LogValue.hi) = q11EdgeS000G016082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P03.a.lo = N3.frac (1709220781801) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1709220781801 : Int) * 1099511627776 = (1709220781801 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082P03AtanValue.lo = q11EdgeS000G016082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P03.a.hi = N3.frac (1709220781803) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1709220781803 : Int) * 1099511627776 = (1709220781803 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082P03AtanValue.hi = q11EdgeS000G016082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P03_exact : edge (q11EdgeS000G016082X - pinnedEdge 3) q11EdgeS000G016082Y = q11EdgeS000G016082P03 := by
  rw [q11EdgeS000G016082P03U_exact]
  exact q11EdgeS000G016082P03AtU_exact

end Li2Lean.P0.Q11Data
end
