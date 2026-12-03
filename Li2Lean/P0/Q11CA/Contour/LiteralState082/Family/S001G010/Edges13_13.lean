/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G010.Coordinates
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
def q11EdgeS001G010082F04U : Rat := ((2160291345094322937949 : Rat) / 312969296311169005000)
def q11EdgeS001G010082F04LogArgument : Rat := ((4667627769684877008956446569433330904326601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082F04AtanArgument : Rat := ((2160291345094322937949 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082F04U_exact : q11EdgeS001G010082X + frequencyEdge 4 = q11EdgeS001G010082F04U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 2 + (9 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (2160291345094322937949 : Int) * 312969296311169005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G010082X + frequencyEdge 4) = N3.frac (2160291345094322937949) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082F04U = N3.frac (2160291345094322937949) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2160291345094322937949 : Int) * 312969296311169005000 = (2160291345094322937949 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X + frequencyEdge 4) = q11EdgeS001G010082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082F04LogArgument_exact : q11EdgeS001G010082F04U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082F04LogArgument := by
  have hBridge1 : q11EdgeS001G010082F04U = N3.frac (2160291345094322937949) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2160291345094322937949 : Int) * (2160291345094322937949 : Int) * (97949780433508304960567109672690025000000 : Int) = (4666858695689439077981290319433330904326601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082F04U * q11EdgeS001G010082F04U) = N3.frac (4666858695689439077981290319433330904326601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04U ^ 2) = (q11EdgeS001G010082F04U * q11EdgeS001G010082F04U) := pow_two q11EdgeS001G010082F04U
  have hBridge8 : (q11EdgeS001G010082F04U ^ 2) = N3.frac (4666858695689439077981290319433330904326601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt10 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5546436677500000 : Int) * (5546436677500000 : Int) * (3917991217340332198422684386907601 : Int) = (30762959817517239006250000000000 : Int) * 62593859262233801 * 62593859262233801 := rfl
  have hBridge14 : (q11EdgeS001G010082Y * q11EdgeS001G010082Y) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G010082Y ^ 2) = (q11EdgeS001G010082Y * q11EdgeS001G010082Y) := pow_two q11EdgeS001G010082Y
  have hBridge16 : (q11EdgeS001G010082Y ^ 2) = N3.frac (30762959817517239006250000000000) (3917991217340332198422684386907601) := hBridge15.trans hBridge14
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3917991217340332198422684386907601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4666858695689439077981290319433330904326601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (4667627769684877008956446569433330904326601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082F04U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (4667627769684877008956446569433330904326601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082F04LogArgument = N3.frac (4667627769684877008956446569433330904326601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4667627769684877008956446569433330904326601 : Int) * 97949780433508304960567109672690025000000 = (4667627769684877008956446569433330904326601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082F04U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082F04AtanArgument_exact : q11EdgeS001G010082F04U / q11EdgeS001G010082Y = q11EdgeS001G010082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G010082F04U = N3.frac (2160291345094322937949) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2160291345094322937949 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (2160291345094322937949 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082F04U / q11EdgeS001G010082Y) = N3.frac (2160291345094322937949) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082F04AtanArgument = N3.frac (2160291345094322937949) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2160291345094322937949 : Int) * 27732183387500000000 = (2160291345094322937949 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082F04U / q11EdgeS001G010082Y) = q11EdgeS001G010082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082F04LogK : Int := 6
def q11EdgeS001G010082F04LogDown : Rat := ((818677021305 : Rat) / 1099511627776)
def q11EdgeS001G010082F04LogUp : Rat := ((409338510653 : Rat) / 549755813888)
def q11EdgeS001G010082F04LogY : Rat := ((-280834606471 : Rat) / 1918188649081)
theorem q11EdgeS001G010082F04LogK_exact : logRed q11EdgeS001G010082F04LogArgument = q11EdgeS001G010082F04LogK := by
  have hBridge1 : q11EdgeS001G010082F04LogArgument = N3.frac (4667627769684877008956446569433330904326601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-30888774237682305191114008063667557766599 : Int) * 4667627769684877008956446569433330904326601 + (1471951236288939697383515812675829891522385 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082F04LogArgument.num = (4667627769684877008956446569433330904326601 : Int) ∧ q11EdgeS001G010082F04LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-30888774237682305191114008063667557766599) (1471951236288939697383515812675829891522385) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4667627769684877008956446569433330904326601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4667627769684877008956446569433330904326601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4667627769684877008956446569433330904326601 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3134392973872265758738147509526080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4667627769684877008956446569433330904326601 : Int) * 1 * (3134392973872265758738147509526080800000000 : Int) = (4667627769684877008956446569433330904326601 : Int) * 97949780433508304960567109672690025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082F04LogArgument / pow2z (5 : Int)) = N3.frac (4667627769684877008956446569433330904326601) (3134392973872265758738147509526080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3134392973872265758738147509526080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3134392973872265758738147509526080799999999 rfl
  have hInt41 : (4 : Int) * 3134392973872265758738147509526080800000000 < (4667627769684877008956446569433330904326601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465311413565567991916749670195669512979802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G010082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G010082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4667627769684877008956446569433330904326601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G010082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G010082F04LogDown_exact : rdn (q11EdgeS001G010082F04LogArgument / pow2z q11EdgeS001G010082F04LogK) = q11EdgeS001G010082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogArgument = N3.frac (4667627769684877008956446569433330904326601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6268785947744531517476295019052161600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4667627769684877008956446569433330904326601 : Int) * 1 * (6268785947744531517476295019052161600000000 : Int) = (4667627769684877008956446569433330904326601 : Int) * 97949780433508304960567109672690025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F04LogArgument / pow2z q11EdgeS001G010082F04LogK) = N3.frac (4667627769684877008956446569433330904326601) (6268785947744531517476295019052161600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6268785947744531517476295019052161600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818677021305 : Int) * 6268785947744531517476295019052161600000000 ≤ (4667627769684877008956446569433330904326601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545100857875941501380785416284298647269376 rfl
  have hInt18 : (4667627769684877008956446569433330904326601 : Int) * 1099511627776 < ((818677021305 : Int)+1) * 6268785947744531517476295019052161600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5723685089868590016095509602767862952730623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082F04LogArgument / pow2z q11EdgeS001G010082F04LogK)) = N3.frac (818677021305) 1099511627776 := root129_rdn_cert (818677021305 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F04LogDown = N3.frac (818677021305) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818677021305 : Int) * 1099511627776 = (818677021305 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082F04LogArgument / pow2z q11EdgeS001G010082F04LogK)) = q11EdgeS001G010082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F04LogUp_exact : rup (q11EdgeS001G010082F04LogArgument / pow2z q11EdgeS001G010082F04LogK) = q11EdgeS001G010082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G010082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogArgument = N3.frac (4667627769684877008956446569433330904326601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6268785947744531517476295019052161600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4667627769684877008956446569433330904326601 : Int) * 1 * (6268785947744531517476295019052161600000000 : Int) = (4667627769684877008956446569433330904326601 : Int) * 97949780433508304960567109672690025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F04LogArgument / pow2z q11EdgeS001G010082F04LogK) = N3.frac (4667627769684877008956446569433330904326601) (6268785947744531517476295019052161600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6268785947744531517476295019052161600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818677021306 : Int)-1) * 6268785947744531517476295019052161600000000 < (4667627769684877008956446569433330904326601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545100857875941501380785416284298647269375 rfl
  have hInt18 : (4667627769684877008956446569433330904326601 : Int) * 1099511627776 ≤ (818677021306 : Int) * 6268785947744531517476295019052161600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5723685089868590016095509602767862952730624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082F04LogArgument / pow2z q11EdgeS001G010082F04LogK)) = N3.frac (818677021306) 1099511627776 := root129_rup_cert (818677021306 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F04LogUp = N3.frac (409338510653) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818677021306 : Int) * 549755813888 = (409338510653 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082F04LogArgument / pow2z q11EdgeS001G010082F04LogK)) = q11EdgeS001G010082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F04LogY_exact : logCoordinate q11EdgeS001G010082F04LogDown = q11EdgeS001G010082F04LogY := by
  have hBridge1 : q11EdgeS001G010082F04LogDown = N3.frac (818677021305) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818677021305 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-280834606471 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082F04LogDown - (1 : Rat)) = N3.frac (-280834606471) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818677021305 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1918188649081 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082F04LogDown + (1 : Rat)) = N3.frac (1918188649081) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-280834606471 : Int) * 1099511627776 * (1918188649081 : Int) = (-280834606471 : Int) * 1099511627776 * (1918188649081 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082F04LogDown - (1 : Rat)) / (q11EdgeS001G010082F04LogDown + (1 : Rat))) = N3.frac (-280834606471) (1918188649081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082F04LogDown = ((q11EdgeS001G010082F04LogDown - (1 : Rat)) / (q11EdgeS001G010082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082F04LogDown = N3.frac (-280834606471) (1918188649081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt23 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-280834606471 : Int) * 1918188649081 = (-280834606471 : Int) * 1918188649081 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082F04LogDown = q11EdgeS001G010082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082F04LogH0 : Rat := ((2353686474972784501539611246158859317768833048097524375130497896167089256593319303443364792811629834998770629637311788654383788 : Rat) / 2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465)
def q11EdgeS001G010082F04LogH1 : Rat := ((214460916948070209126444623648699876882304592515335059008416465939423992101939088780652896743092384803 : Rat) / 635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065)
def q11EdgeS001G010082F04LogH2 : Rat := ((35058320981085050931160919720751944115044797868805424351534824317009235864928 : Rat) / 172604112563312283624440196156332280439349606999964404928192089145284055616665)
def q11EdgeS001G010082F04LogH3 : Rat := ((1363031772490512305402935475535331224634870511183759 : Rat) / 9382066382949600165551902649374991793835266284725653)
def q11EdgeS001G010082F04LogH4 : Rat := ((41183737313820602299254740 : Rat) / 364265321652855984452311539)
def q11EdgeS001G010082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F04LogP1 : Rat := ((78868076191721435073841 : Rat) / 3679447693463191762144561)
def q11EdgeS001G010082F04LogP2 : Rat := ((6220173442183177461222623866605029969122493281 : Rat) / 13538335328931601970493366016414129572633861882721)
def q11EdgeS001G010082F04LogP3 : Rat := ((490573112963825024676745094900325674671935146227549476561152261362321 : Rat) / 49813596699368624422637863248580744715541012121201848464124701052030030481)
def q11EdgeS001G010082F04LogP4 : Rat := ((38690557650840918522973453631523882105434611047726994016316160509086853865027281181890144961 : Rat) / 183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841)
def q11EdgeS001G010082F04LogP5 : Rat := ((3051449848706712262606077410431796791503059620772672098614838082478617352879129125116490815023119110032889229065201 : Rat) / 674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801)
def q11EdgeS001G010082F04LogP6 : Rat := ((240661979163017828487253948665104483200982872962686986063104473604991011661057109211692507824121234675405022441046239819638617846838507041 : Rat) / 2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361)
theorem q11EdgeS001G010082F04LogH6_exact : hsum (q11EdgeS001G010082F04LogY ^ 2) 6 0 = q11EdgeS001G010082F04LogH6 := by
  have hBridge1 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt2 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge6 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge8 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082F04LogH5_exact : hsum (q11EdgeS001G010082F04LogY ^ 2) 5 1 = q11EdgeS001G010082F04LogH5 := by
  have hBridge1 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt2 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge6 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge8 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78868076191721435073841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3679447693463191762144561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH6)) = q11EdgeS001G010082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 5 0 q11EdgeS001G010082F04LogH6 q11EdgeS001G010082F04LogH5 q11EdgeS001G010082F04LogH6_exact hBridge32
theorem q11EdgeS001G010082F04LogH4_exact : hsum (q11EdgeS001G010082F04LogY ^ 2) 4 2 = q11EdgeS001G010082F04LogH4 := by
  have hBridge1 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt2 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge6 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge8 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogH4 = N3.frac (41183737313820602299254740) (364265321652855984452311539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40473924628095109383590171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78868076191721435073841 : Int) * (1 : Int) * (40473924628095109383590171 : Int) = (78868076191721435073841 : Int) * 3679447693463191762144561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH5) = N3.frac (78868076191721435073841) (40473924628095109383590171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40473924628095109383590171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364265321652855984452311539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40473924628095109383590171 + (78868076191721435073841 : Int) * 9) * (364265321652855984452311539 : Int) = (41183737313820602299254740 : Int) * 9 * 40473924628095109383590171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH5)) = N3.frac (41183737313820602299254740) (364265321652855984452311539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364265321652855984452311539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364265321652855984452311539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41183737313820602299254740 : Int) * 364265321652855984452311539 = (41183737313820602299254740 : Int) * 364265321652855984452311539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH5)) = q11EdgeS001G010082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 4 1 q11EdgeS001G010082F04LogH5 q11EdgeS001G010082F04LogH4 q11EdgeS001G010082F04LogH5_exact hBridge32
theorem q11EdgeS001G010082F04LogH3_exact : hsum (q11EdgeS001G010082F04LogY ^ 2) 3 3 = q11EdgeS001G010082F04LogH3 := by
  have hBridge1 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt2 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge6 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge8 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogH3 = N3.frac (1363031772490512305402935475535331224634870511183759) (9382066382949600165551902649374991793835266284725653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F04LogH4 = N3.frac (41183737313820602299254740) (364265321652855984452311539) := rfl
  have hInt19 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364265321652855984452311539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1340295197564228595078843235624998827690752326389379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78868076191721435073841 : Int) * (41183737313820602299254740 : Int) * (1340295197564228595078843235624998827690752326389379 : Int) = (3248082132326244332013177130047485277731169256340 : Int) * 3679447693463191762144561 * 364265321652855984452311539 := rfl
  have hBridge23 : ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH4) = N3.frac (3248082132326244332013177130047485277731169256340) (1340295197564228595078843235624998827690752326389379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1340295197564228595078843235624998827690752326389379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9382066382949600165551902649374991793835266284725653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1340295197564228595078843235624998827690752326389379 + (3248082132326244332013177130047485277731169256340 : Int) * 7) * (9382066382949600165551902649374991793835266284725653 : Int) = (1363031772490512305402935475535331224634870511183759 : Int) * 7 * 1340295197564228595078843235624998827690752326389379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH4)) = N3.frac (1363031772490512305402935475535331224634870511183759) (9382066382949600165551902649374991793835266284725653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9382066382949600165551902649374991793835266284725653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9382066382949600165551902649374991793835266284725653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1363031772490512305402935475535331224634870511183759 : Int) * 9382066382949600165551902649374991793835266284725653 = (1363031772490512305402935475535331224634870511183759 : Int) * 9382066382949600165551902649374991793835266284725653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH4)) = q11EdgeS001G010082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 3 2 q11EdgeS001G010082F04LogH4 q11EdgeS001G010082F04LogH3 q11EdgeS001G010082F04LogH4_exact hBridge32
theorem q11EdgeS001G010082F04LogH2_exact : hsum (q11EdgeS001G010082F04LogY ^ 2) 2 4 = q11EdgeS001G010082F04LogH2 := by
  have hBridge1 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt2 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge6 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge8 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogH2 = N3.frac (35058320981085050931160919720751944115044797868805424351534824317009235864928) (172604112563312283624440196156332280439349606999964404928192089145284055616665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F04LogH3 = N3.frac (1363031772490512305402935475535331224634870511183759) (9382066382949600165551902649374991793835266284725653) := rfl
  have hInt19 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9382066382949600165551902649374991793835266284725653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34520822512662456724888039231266456087869921399992880985638417829056811123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78868076191721435073841 : Int) * (1363031772490512305402935475535331224634870511183759 : Int) * (34520822512662456724888039231266456087869921399992880985638417829056811123333 : Int) = (107499693684518841254576097897097605434975293762508673179281297590484948319 : Int) * 3679447693463191762144561 * 9382066382949600165551902649374991793835266284725653 := rfl
  have hBridge23 : ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH3) = N3.frac (107499693684518841254576097897097605434975293762508673179281297590484948319) (34520822512662456724888039231266456087869921399992880985638417829056811123333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34520822512662456724888039231266456087869921399992880985638417829056811123333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (172604112563312283624440196156332280439349606999964404928192089145284055616665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34520822512662456724888039231266456087869921399992880985638417829056811123333 + (107499693684518841254576097897097605434975293762508673179281297590484948319 : Int) * 5) * (172604112563312283624440196156332280439349606999964404928192089145284055616665 : Int) = (35058320981085050931160919720751944115044797868805424351534824317009235864928 : Int) * 5 * 34520822512662456724888039231266456087869921399992880985638417829056811123333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH3)) = N3.frac (35058320981085050931160919720751944115044797868805424351534824317009235864928) (172604112563312283624440196156332280439349606999964404928192089145284055616665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (172604112563312283624440196156332280439349606999964404928192089145284055616665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (172604112563312283624440196156332280439349606999964404928192089145284055616665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35058320981085050931160919720751944115044797868805424351534824317009235864928 : Int) * 172604112563312283624440196156332280439349606999964404928192089145284055616665 = (35058320981085050931160919720751944115044797868805424351534824317009235864928 : Int) * 172604112563312283624440196156332280439349606999964404928192089145284055616665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH3)) = q11EdgeS001G010082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 2 3 q11EdgeS001G010082F04LogH3 q11EdgeS001G010082F04LogH2 q11EdgeS001G010082F04LogH3_exact hBridge32
theorem q11EdgeS001G010082F04LogH1_exact : hsum (q11EdgeS001G010082F04LogY ^ 2) 1 5 = q11EdgeS001G010082F04LogH1 := by
  have hBridge1 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt2 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge6 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge8 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogH1 = N3.frac (214460916948070209126444623648699876882304592515335059008416465939423992101939088780652896743092384803) (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F04LogH2 = N3.frac (35058320981085050931160919720751944115044797868805424351534824317009235864928) (172604112563312283624440196156332280439349606999964404928192089145284055616665) := rfl
  have hInt19 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (172604112563312283624440196156332280439349606999964404928192089145284055616665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78868076191721435073841 : Int) * (35058320981085050931160919720751944115044797868805424351534824317009235864928 : Int) * (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 : Int) = (2764982330290041969075645485900722096203321339597822279060439852771194816968655809197741317182148448 : Int) * 3679447693463191762144561 * 172604112563312283624440196156332280439349606999964404928192089145284055616665 := rfl
  have hBridge23 : ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH2) = N3.frac (2764982330290041969075645485900722096203321339597822279060439852771194816968655809197741317182148448) (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 + (2764982330290041969075645485900722096203321339597822279060439852771194816968655809197741317182148448 : Int) * 3) * (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 : Int) = (214460916948070209126444623648699876882304592515335059008416465939423992101939088780652896743092384803 : Int) * 3 * 635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH2)) = N3.frac (214460916948070209126444623648699876882304592515335059008416465939423992101939088780652896743092384803) (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (214460916948070209126444623648699876882304592515335059008416465939423992101939088780652896743092384803 : Int) * 635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 = (214460916948070209126444623648699876882304592515335059008416465939423992101939088780652896743092384803 : Int) * 635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH2)) = q11EdgeS001G010082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 1 4 q11EdgeS001G010082F04LogH2 q11EdgeS001G010082F04LogH1 q11EdgeS001G010082F04LogH2_exact hBridge32
theorem q11EdgeS001G010082F04LogH0_exact : hsum (q11EdgeS001G010082F04LogY ^ 2) 0 6 = q11EdgeS001G010082F04LogH0 := by
  have hBridge1 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt2 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge6 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge8 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F04LogH0 = N3.frac (2353686474972784501539611246158859317768833048097524375130497896167089256593319303443364792811629834998770629637311788654383788) (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F04LogH1 = N3.frac (214460916948070209126444623648699876882304592515335059008416465939423992101939088780652896743092384803) (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065) := rfl
  have hInt19 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (78868076191721435073841 : Int) * (214460916948070209126444623648699876882304592515335059008416465939423992101939088780652896743092384803 : Int) * (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 : Int) = (16914119938006844071256177730551571197213715392690886792336824910190040825094602901968715374372820534808937928410037091238323 : Int) * 3679447693463191762144561 * 635087803853340501472106934488397464358303813527211710188068078259958391854911298914365466277730709065 := rfl
  have hBridge23 : ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH1) = N3.frac (16914119938006844071256177730551571197213715392690886792336824910190040825094602901968715374372820534808937928410037091238323) (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 + (16914119938006844071256177730551571197213715392690886792336824910190040825094602901968715374372820534808937928410037091238323 : Int) * 1) * (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 : Int) = (2353686474972784501539611246158859317768833048097524375130497896167089256593319303443364792811629834998770629637311788654383788 : Int) * 1 * 2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH1)) = N3.frac (2353686474972784501539611246158859317768833048097524375130497896167089256593319303443364792811629834998770629637311788654383788) (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2353686474972784501539611246158859317768833048097524375130497896167089256593319303443364792811629834998770629637311788654383788 : Int) * 2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 = (2353686474972784501539611246158859317768833048097524375130497896167089256593319303443364792811629834998770629637311788654383788 : Int) * 2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F04LogY ^ 2) * q11EdgeS001G010082F04LogH1)) = q11EdgeS001G010082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 0 5 q11EdgeS001G010082F04LogH1 q11EdgeS001G010082F04LogH0 q11EdgeS001G010082F04LogH1_exact hBridge32
theorem q11EdgeS001G010082F04LogP0_exact : (q11EdgeS001G010082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F04LogP0 := by
  have hBridge1 : q11EdgeS001G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082F04LogP1_exact : (q11EdgeS001G010082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F04LogP1 := by
  have hBridge1 : q11EdgeS001G010082F04LogP1 = N3.frac (78868076191721435073841) (3679447693463191762144561) := rfl
  have hBridge2 : q11EdgeS001G010082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt4 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge8 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge10 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (78868076191721435073841 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1 * 3679447693463191762144561 := rfl
  have hBridge15 : (q11EdgeS001G010082F04LogP0 * (q11EdgeS001G010082F04LogY ^ 2)) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78868076191721435073841 : Int) * 3679447693463191762144561 = (78868076191721435073841 : Int) * 3679447693463191762144561 := rfl
  have hBridge19 : (q11EdgeS001G010082F04LogP0 * (q11EdgeS001G010082F04LogY ^ 2)) = q11EdgeS001G010082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 0 q11EdgeS001G010082F04LogP0 q11EdgeS001G010082F04LogP1 q11EdgeS001G010082F04LogP0_exact hBridge19
theorem q11EdgeS001G010082F04LogP2_exact : (q11EdgeS001G010082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F04LogP2 := by
  have hBridge1 : q11EdgeS001G010082F04LogP2 = N3.frac (6220173442183177461222623866605029969122493281) (13538335328931601970493366016414129572633861882721) := rfl
  have hBridge2 : q11EdgeS001G010082F04LogP1 = N3.frac (78868076191721435073841) (3679447693463191762144561) := rfl
  have hBridge3 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt4 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge8 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge10 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge9.trans hBridge8
  have hInt11 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13538335328931601970493366016414129572633861882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78868076191721435073841 : Int) * (78868076191721435073841 : Int) * (13538335328931601970493366016414129572633861882721 : Int) = (6220173442183177461222623866605029969122493281 : Int) * 3679447693463191762144561 * 3679447693463191762144561 := rfl
  have hBridge15 : (q11EdgeS001G010082F04LogP1 * (q11EdgeS001G010082F04LogY ^ 2)) = N3.frac (6220173442183177461222623866605029969122493281) (13538335328931601970493366016414129572633861882721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13538335328931601970493366016414129572633861882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13538335328931601970493366016414129572633861882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6220173442183177461222623866605029969122493281 : Int) * 13538335328931601970493366016414129572633861882721 = (6220173442183177461222623866605029969122493281 : Int) * 13538335328931601970493366016414129572633861882721 := rfl
  have hBridge19 : (q11EdgeS001G010082F04LogP1 * (q11EdgeS001G010082F04LogY ^ 2)) = q11EdgeS001G010082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 1 q11EdgeS001G010082F04LogP1 q11EdgeS001G010082F04LogP2 q11EdgeS001G010082F04LogP1_exact hBridge19
theorem q11EdgeS001G010082F04LogP3_exact : (q11EdgeS001G010082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F04LogP3 := by
  have hBridge1 : q11EdgeS001G010082F04LogP3 = N3.frac (490573112963825024676745094900325674671935146227549476561152261362321) (49813596699368624422637863248580744715541012121201848464124701052030030481) := rfl
  have hBridge2 : q11EdgeS001G010082F04LogP2 = N3.frac (6220173442183177461222623866605029969122493281) (13538335328931601970493366016414129572633861882721) := rfl
  have hBridge3 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt4 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge8 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge10 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge9.trans hBridge8
  have hInt11 : (13538335328931601970493366016414129572633861882721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49813596699368624422637863248580744715541012121201848464124701052030030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6220173442183177461222623866605029969122493281 : Int) * (78868076191721435073841 : Int) * (49813596699368624422637863248580744715541012121201848464124701052030030481 : Int) = (490573112963825024676745094900325674671935146227549476561152261362321 : Int) * 13538335328931601970493366016414129572633861882721 * 3679447693463191762144561 := rfl
  have hBridge15 : (q11EdgeS001G010082F04LogP2 * (q11EdgeS001G010082F04LogY ^ 2)) = N3.frac (490573112963825024676745094900325674671935146227549476561152261362321) (49813596699368624422637863248580744715541012121201848464124701052030030481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49813596699368624422637863248580744715541012121201848464124701052030030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49813596699368624422637863248580744715541012121201848464124701052030030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (490573112963825024676745094900325674671935146227549476561152261362321 : Int) * 49813596699368624422637863248580744715541012121201848464124701052030030481 = (490573112963825024676745094900325674671935146227549476561152261362321 : Int) * 49813596699368624422637863248580744715541012121201848464124701052030030481 := rfl
  have hBridge19 : (q11EdgeS001G010082F04LogP2 * (q11EdgeS001G010082F04LogY ^ 2)) = q11EdgeS001G010082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 2 q11EdgeS001G010082F04LogP2 q11EdgeS001G010082F04LogP3 q11EdgeS001G010082F04LogP2_exact hBridge19
theorem q11EdgeS001G010082F04LogP4_exact : (q11EdgeS001G010082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F04LogP4 := by
  have hBridge1 : q11EdgeS001G010082F04LogP4 = N3.frac (38690557650840918522973453631523882105434611047726994016316160509086853865027281181890144961) (183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841) := rfl
  have hBridge2 : q11EdgeS001G010082F04LogP3 = N3.frac (490573112963825024676745094900325674671935146227549476561152261362321) (49813596699368624422637863248580744715541012121201848464124701052030030481) := rfl
  have hBridge3 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt4 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge8 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge10 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge9.trans hBridge8
  have hInt11 : (49813596699368624422637863248580744715541012121201848464124701052030030481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (490573112963825024676745094900325674671935146227549476561152261362321 : Int) * (78868076191721435073841 : Int) * (183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841 : Int) = (38690557650840918522973453631523882105434611047726994016316160509086853865027281181890144961 : Int) * 49813596699368624422637863248580744715541012121201848464124701052030030481 * 3679447693463191762144561 := rfl
  have hBridge15 : (q11EdgeS001G010082F04LogP3 * (q11EdgeS001G010082F04LogY ^ 2)) = N3.frac (38690557650840918522973453631523882105434611047726994016316160509086853865027281181890144961) (183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38690557650840918522973453631523882105434611047726994016316160509086853865027281181890144961 : Int) * 183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841 = (38690557650840918522973453631523882105434611047726994016316160509086853865027281181890144961 : Int) * 183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841 := rfl
  have hBridge19 : (q11EdgeS001G010082F04LogP3 * (q11EdgeS001G010082F04LogY ^ 2)) = q11EdgeS001G010082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 3 q11EdgeS001G010082F04LogP3 q11EdgeS001G010082F04LogP4 q11EdgeS001G010082F04LogP3_exact hBridge19
theorem q11EdgeS001G010082F04LogP5_exact : (q11EdgeS001G010082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F04LogP5 := by
  have hBridge1 : q11EdgeS001G010082F04LogP5 = N3.frac (3051449848706712262606077410431796791503059620772672098614838082478617352879129125116490815023119110032889229065201) (674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801) := rfl
  have hBridge2 : q11EdgeS001G010082F04LogP4 = N3.frac (38690557650840918522973453631523882105434611047726994016316160509086853865027281181890144961) (183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841) := rfl
  have hBridge3 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt4 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge8 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge10 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge9.trans hBridge8
  have hInt11 : (183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38690557650840918522973453631523882105434611047726994016316160509086853865027281181890144961 : Int) * (78868076191721435073841 : Int) * (674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801 : Int) = (3051449848706712262606077410431796791503059620772672098614838082478617352879129125116490815023119110032889229065201 : Int) * 183286523478597547322397383690735198949005429589382888943165390551214543103870504737190610758363841 * 3679447693463191762144561 := rfl
  have hBridge15 : (q11EdgeS001G010082F04LogP4 * (q11EdgeS001G010082F04LogY ^ 2)) = N3.frac (3051449848706712262606077410431796791503059620772672098614838082478617352879129125116490815023119110032889229065201) (674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3051449848706712262606077410431796791503059620772672098614838082478617352879129125116490815023119110032889229065201 : Int) * 674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801 = (3051449848706712262606077410431796791503059620772672098614838082478617352879129125116490815023119110032889229065201 : Int) * 674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801 := rfl
  have hBridge19 : (q11EdgeS001G010082F04LogP4 * (q11EdgeS001G010082F04LogY ^ 2)) = q11EdgeS001G010082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 4 q11EdgeS001G010082F04LogP4 q11EdgeS001G010082F04LogP5 q11EdgeS001G010082F04LogP4_exact hBridge19
theorem q11EdgeS001G010082F04LogP6_exact : (q11EdgeS001G010082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F04LogP6 := by
  have hBridge1 : q11EdgeS001G010082F04LogP6 = N3.frac (240661979163017828487253948665104483200982872962686986063104473604991011661057109211692507824121234675405022441046239819638617846838507041) (2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361) := rfl
  have hBridge2 : q11EdgeS001G010082F04LogP5 = N3.frac (3051449848706712262606077410431796791503059620772672098614838082478617352879129125116490815023119110032889229065201) (674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801) := rfl
  have hBridge3 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hInt4 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge8 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge10 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge9.trans hBridge8
  have hInt11 : (674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3051449848706712262606077410431796791503059620772672098614838082478617352879129125116490815023119110032889229065201 : Int) * (78868076191721435073841 : Int) * (2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361 : Int) = (240661979163017828487253948665104483200982872962686986063104473604991011661057109211692507824121234675405022441046239819638617846838507041 : Int) * 674393176056212888158255431003840619501188840607455552189945475110216223886933535509782417730810105184404528631717677218801 * 3679447693463191762144561 := rfl
  have hBridge15 : (q11EdgeS001G010082F04LogP5 * (q11EdgeS001G010082F04LogY ^ 2)) = N3.frac (240661979163017828487253948665104483200982872962686986063104473604991011661057109211692507824121234675405022441046239819638617846838507041) (2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (240661979163017828487253948665104483200982872962686986063104473604991011661057109211692507824121234675405022441046239819638617846838507041 : Int) * 2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361 = (240661979163017828487253948665104483200982872962686986063104473604991011661057109211692507824121234675405022441046239819638617846838507041 : Int) * 2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361 := rfl
  have hBridge19 : (q11EdgeS001G010082F04LogP5 * (q11EdgeS001G010082F04LogY ^ 2)) = q11EdgeS001G010082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04LogY ^ 2) 5 q11EdgeS001G010082F04LogP5 q11EdgeS001G010082F04LogP6 q11EdgeS001G010082F04LogP5_exact hBridge19
def q11EdgeS001G010082F04LogPositive : QI := ⟨((4248459434719 : Rat) / 1099511627776), ((4248459434785 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082F04LogPositive_exact : logPos q11EdgeS001G010082F04LogArgument q11EdgeS001G010082F04LogK = q11EdgeS001G010082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082F04LogArgument q11EdgeS001G010082F04LogK q11EdgeS001G010082F04LogDown q11EdgeS001G010082F04LogUp q11EdgeS001G010082F04LogY q11EdgeS001G010082F04LogH0 q11EdgeS001G010082F04LogP6 q11EdgeS001G010082F04LogPositive
    q11EdgeS001G010082F04LogDown_exact q11EdgeS001G010082F04LogUp_exact q11EdgeS001G010082F04LogY_exact q11EdgeS001G010082F04LogH0_exact q11EdgeS001G010082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F04LogDown = N3.frac (818677021305) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082F04LogUp = N3.frac (409338510653) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082F04LogY = N3.frac (-280834606471) (1918188649081) := rfl
  have hBridge7 : q11EdgeS001G010082F04LogH0 = N3.frac (2353686474972784501539611246158859317768833048097524375130497896167089256593319303443364792811629834998770629637311788654383788) (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465) := rfl
  have hBridge8 : q11EdgeS001G010082F04LogP6 = N3.frac (240661979163017828487253948665104483200982872962686986063104473604991011661057109211692507824121234675405022441046239819638617846838507041) (2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818677021305 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818677021304 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1918188649081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1918188649080 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-280834606471 : Int) * 1 < (0 : Int) * 1918188649081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 280834606470 rfl
  have hBridge16 : q11EdgeS001G010082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082F04LogY) = N3.frac (280834606471) (1918188649081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-280834606471) (1918188649081))
  have hInt18 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-280834606471 : Int) * (2353686474972784501539611246158859317768833048097524375130497896167089256593319303443364792811629834998770629637311788654383788 : Int) * (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 : Int) = (-660996614955097125924964617933349166855861766811367673119103555940377930636916768670165186825350514344002412542987345625082993731982292148 : Int) * 1918188649081 * 2336772355034777657468355068428307746571619332704833488338161071256899215768224700541396077437257014463961691708901751563145465 := rfl
  have hBridge22 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0) = N3.frac (-660996614955097125924964617933349166855861766811367673119103555940377930636916768670165186825350514344002412542987345625082993731982292148) (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-660996614955097125924964617933349166855861766811367673119103555940377930636916768670165186825350514344002412542987345625082993731982292148 : Int) * (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 : Int) = (-1321993229910194251849929235866698333711723533622735346238207111880755861273833537340330373650701028688004825085974691250165987463964584296 : Int) * 1 * 4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) = N3.frac (-1321993229910194251849929235866698333711723533622735346238207111880755861273833537340330373650701028688004825085974691250165987463964584296) (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4759782602908455787920515877112224070084402708244544324980387461474277505113570554404764489251394176107517369950374456606756526172121744226876421830851077689241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (280834606471 : Int) * (240661979163017828487253948665104483200982872962686986063104473604991011661057109211692507824121234675405022441046239819638617846838507041 : Int) * (4759782602908455787920515877112224070084402708244544324980387461474277505113570554404764489251394176107517369950374456606756526172121744226876421830851077689241 : Int) = (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311 : Int) * 1918188649081 * 2481394416127348713246504375148795500821124019005720474076751823732672191092307994846385696482576221674028212850079362223303458737146433853789091361 := rfl
  have hBridge32 : ((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) = N3.frac (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311) (4759782602908455787920515877112224070084402708244544324980387461474277505113570554404764489251394176107517369950374456606756526172121744226876421830851077689241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1918188649081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-280834606471 : Int) * (-280834606471 : Int) * (3679447693463191762144561 : Int) = (78868076191721435073841 : Int) * 1918188649081 * 1918188649081 := rfl
  have hBridge37 : (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) = N3.frac (78868076191721435073841) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082F04LogY ^ 2) = (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogY) := pow_two q11EdgeS001G010082F04LogY
  have hBridge39 : (q11EdgeS001G010082F04LogY ^ 2) = N3.frac (78868076191721435073841) (3679447693463191762144561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3679447693463191762144561 - (78868076191721435073841 : Int) * 1) * (3679447693463191762144561 : Int) = (3600579617271470327070720 : Int) * 1 * 3679447693463191762144561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2)) = N3.frac (3600579617271470327070720) (3679447693463191762144561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4759782602908455787920515877112224070084402708244544324980387461474277505113570554404764489251394176107517369950374456606756526172121744226876421830851077689241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3679447693463191762144561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4657757807815124040216894300025174353633230034243304625222880712630407397995134784976220231606713757503848048403628236296229000595052896118993062622795210424320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3600579617271470327070720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311 : Int) * 3679447693463191762144561 * (4657757807815124040216894300025174353633230034243304625222880712630407397995134784976220231606713757503848048403628236296229000595052896118993062622795210424320 : Int) = (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311 : Int) * 4759782602908455787920515877112224070084402708244544324980387461474277505113570554404764489251394176107517369950374456606756526172121744226876421830851077689241 * (3600579617271470327070720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))) = N3.frac (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311) (4657757807815124040216894300025174353633230034243304625222880712630407397995134784976220231606713757503848048403628236296229000595052896118993062622795210424320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4657757807815124040216894300025174353633230034243304625222880712630407397995134784976220231606713757503848048403628236296229000595052896118993062622795210424320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311 : Int) * (2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160 : Int) = (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311 : Int) * 1 * 4657757807815124040216894300025174353633230034243304625222880712630407397995134784976220231606713757503848048403628236296229000595052896118993062622795210424320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2)))) = N3.frac (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311) (2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G010082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G010082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G010082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409338510653 : Int) * 1099511627776 - (818677021305 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G010082F04LogUp - q11EdgeS001G010082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818677021305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818677021305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818677021305 : Int) = (1 : Int) * 1099511627776 * (818677021305 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082F04LogUp - q11EdgeS001G010082F04LogDown) / q11EdgeS001G010082F04LogDown) = N3.frac (1) (818677021305) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9781291396411760484455478030052866142629783071910939712968049496523855535789783048450062486374098890758080901647619296222080901249611081849885431507869941891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1321993229910194251849929235866698333711723533622735346238207111880755861273833537340330373650701028688004825085974691250165987463964584296 : Int) * 2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160 - (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311 : Int) * 4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665) * (9781291396411760484455478030052866142629783071910939712968049496523855535789783048450062486374098890758080901647619296222080901249611081849885431507869941891072 : Int) = (-2884813259547814878091581850744797113578458921916385728383131452866958988709397981712100893203336284904555501414963087976419513871966222755948580940484943026199 : Int) * 4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 * 2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) = N3.frac (-2884813259547814878091581850744797113578458921916385728383131452866958988709397981712100893203336284904555501414963087976419513871966222755948580940484943026199) (9781291396411760484455478030052866142629783071910939712968049496523855535789783048450062486374098890758080901647619296222080901249611081849885431507869941891072) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9781291396411760484455478030052866142629783071910939712968049496523855535789783048450062486374098890758080901647619296222080901249611081849885431507869941891072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2884813259547814878091581850744797113578458921916385728383131452866958988709397981712100893203336284904555501414963087976419513871966222755948580940484943026199 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 9781291396411760484455478030052866142629783071910939712968049496523855535789783048450062486374098890758080901647619296222080901249611081849885431507869941891072) * (4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 : Int) = (18021790534210471123930286459822892274046420642156385196907189165639585720084759377868363631015140814471421448001387347393163614403319062479473702983937983176809461955309260797 : Int) * 9781291396411760484455478030052866142629783071910939712968049496523855535789783048450062486374098890758080901647619296222080901249611081849885431507869941891072 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) + ((q11EdgeS001G010082F04LogK : Rat) * L2.lo)) = N3.frac (18021790534210471123930286459822892274046420642156385196907189165639585720084759377868363631015140814471421448001387347393163614403319062479473702983937983176809461955309260797) (4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1321993229910194251849929235866698333711723533622735346238207111880755861273833537340330373650701028688004825085974691250165987463964584296 : Int) * 2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160 + (67586212210778113819974935912805453309845855528887185597785006417417257461325145301322534466646175421462008899768144557262501260451249476348397662311 : Int) * 4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665) * (48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360 : Int) = (-14424066294900453477605228473285038259554465570568402709702395469227824674015465095184848363361134976923638139373411066091835497954806060840790426695792013313933 : Int) * 4482370206913987063552425759215734950295141797015667230714425952974055285395419271937156311097124497112817954778433649133064679575441567665 * 2328878903907562020108447150012587176816615017121652312611440356315203698997567392488110115803356878751924024201814118148114500297526448059496531311397605212160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) = N3.frac (-14424066294900453477605228473285038259554465570568402709702395469227824674015465095184848363361134976923638139373411066091835497954806060840790426695792013313933) (48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818677021305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-14424066294900453477605228473285038259554465570568402709702395469227824674015465095184848363361134976923638139373411066091835497954806060840790426695792013313933 : Int) * 818677021305 + (1 : Int) * 48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360) * (48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360 : Int) = (-14424066294840715075635547941819962695825633020648994396867711468551248181615950870274049167197478934106778129576399673585498592027801120270323934348430590314381 : Int) * 48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360 * 818677021305 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) + ((q11EdgeS001G010082F04LogUp - q11EdgeS001G010082F04LogDown) / q11EdgeS001G010082F04LogDown)) = N3.frac (-14424066294840715075635547941819962695825633020648994396867711468551248181615950870274049167197478934106778129576399673585498592027801120270323934348430590314381) (48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-14424066294840715075635547941819962695825633020648994396867711468551248181615950870274049167197478934106778129576399673585498592027801120270323934348430590314381 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360) * (4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 : Int) = (18021790534486880207784561214709173829851658024075723445095860209792882663112263395048059806103345768797049848049608814699237890791626497743687398261293411612336363481306050563 : Int) * 48906456982058802422277390150264330713148915359554698564840247482619277678948915242250312431870494453790404508238096481110404506248055409249427157539349709455360 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) + ((q11EdgeS001G010082F04LogUp - q11EdgeS001G010082F04LogDown) / q11EdgeS001G010082F04LogDown)) + ((q11EdgeS001G010082F04LogK : Rat) * L2.hi)) = N3.frac (18021790534486880207784561214709173829851658024075723445095860209792882663112263395048059806103345768797049848049608814699237890791626497743687398261293411612336363481306050563) (4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248459434719 : Int) * 4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 ≤ (18021790534210471123930286459822892274046420642156385196907189165639585720084759377868363631015140814471421448001387347393163614403319062479473702983937983176809461955309260797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 673162617353741132353223971839919813390679077138250580895105004739005965629838614815791554978879858225997261419878198384399244602067586989863940335503544680829104396773097472 rfl
  have hInt115 : (18021790534210471123930286459822892274046420642156385196907189165639585720084759377868363631015140814471421448001387347393163614403319062479473702983937983176809461955309260797 : Int) * 1099511627776 < ((4248459434719 : Int)+1) * 4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3990920575667918949727368197946946442669817764249946227427825091183395241240136975151012227662578124198777338441085287439270618740985792951068062451070791319170895603226902527 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) + ((q11EdgeS001G010082F04LogK : Rat) * L2.lo))) = N3.frac (4248459434719) 1099511627776 := root129_rdn_cert (4248459434719 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248459434785 : Int)-1) * 4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 < (18021790534486880207784561214709173829851658024075723445095860209792882663112263395048059806103345768797049848049608814699237890791626497743687398261293411612336363481306050563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1422756791632351518073576130955949389674572785567441359093738275038602986708235435326875391763525491730150681906144863915088528182942625946394670864232269767217800961891237887 rfl
  have hInt119 : (18021790534486880207784561214709173829851658024075723445095860209792882663112263395048059806103345768797049848049608814699237890791626497743687398261293411612336363481306050563 : Int) * 1099511627776 ≤ (4248459434785 : Int) * 4664083193021660082080592169786866256060496841388196808322930095922401206869975589966803782641457982424774599860963485823669863343053379940932002786574336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3241326401389308564007016038830916866385924055820755449229191820883798220161740154639928390877932490694623917954818621908581335160110753994537331922342066232782199038108762112 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) + ((q11EdgeS001G010082F04LogUp - q11EdgeS001G010082F04LogDown) / q11EdgeS001G010082F04LogDown)) + ((q11EdgeS001G010082F04LogK : Rat) * L2.hi))) = N3.frac (4248459434785) 1099511627776 := root129_rup_cert (4248459434785 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082F04LogPositive.lo = N3.frac (4248459434719) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G010082F04LogPositive.hi = N3.frac (4248459434785) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248459434719 : Int) * 1099511627776 = (4248459434719 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) + ((q11EdgeS001G010082F04LogK : Rat) * L2.lo))) = q11EdgeS001G010082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248459434785 : Int) * 1099511627776 = (4248459434785 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082F04LogY * q11EdgeS001G010082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082F04LogY) * q11EdgeS001G010082F04LogP6) / ((1 : Rat) - (q11EdgeS001G010082F04LogY ^ 2))))) + ((q11EdgeS001G010082F04LogUp - q11EdgeS001G010082F04LogDown) / q11EdgeS001G010082F04LogDown)) + ((q11EdgeS001G010082F04LogK : Rat) * L2.hi))) = q11EdgeS001G010082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082F04LogValue : QI := ⟨((4248459434719 : Rat) / 1099511627776), ((4248459434785 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082F04LogValue_exact : logI q11EdgeS001G010082F04LogArgument = q11EdgeS001G010082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082F04LogArgument q11EdgeS001G010082F04LogK q11EdgeS001G010082F04LogPositive q11EdgeS001G010082F04LogValue q11EdgeS001G010082F04LogK_exact q11EdgeS001G010082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F04LogArgument = N3.frac (4667627769684877008956446569433330904326601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (4667627769684877008956446569433330904326601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4667627769684877008956446569433330904326600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F04LogPositive.lo = N3.frac (4248459434719) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082F04LogPositive.hi = N3.frac (4248459434785) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G010082F04LogValue.lo = N3.frac (4248459434719) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082F04LogValue.hi = N3.frac (4248459434785) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4248459434719 : Int) * 1099511627776 = (4248459434719 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082F04LogPositive.lo = q11EdgeS001G010082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4248459434785 : Int) * 1099511627776 = (4248459434785 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G010082F04LogPositive.hi = q11EdgeS001G010082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082F04AtanMagnitude : Rat := ((2160291345094322937949 : Rat) / 27732183387500000000)
def q11EdgeS001G010082F04AtanReduced : Rat := ((27732183387500000000 : Rat) / 2160291345094322937949)
def q11EdgeS001G010082F04AtanRatio : Rat := ((27732183387500000000 : Rat) / 2160291345094322937949)
def q11EdgeS001G010082F04AtanDown : Rat := ((220542143 : Rat) / 17179869184)
def q11EdgeS001G010082F04AtanUp : Rat := ((14114697153 : Rat) / 1099511627776)
def q11EdgeS001G010082F04AtanIndex : Nat := 0
theorem q11EdgeS001G010082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082F04AtanArgument = q11EdgeS001G010082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082F04AtanArgument = N3.frac (2160291345094322937949) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (2160291345094322937949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2160291345094322937949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082F04AtanMagnitude = N3.frac (2160291345094322937949) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2160291345094322937949 : Int) * 27732183387500000000 = (2160291345094322937949 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082F04AtanArgument = q11EdgeS001G010082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082F04AtanMagnitude = q11EdgeS001G010082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G010082F04AtanMagnitude = N3.frac (2160291345094322937949) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (2160291345094322937949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2132559161706822937948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (2160291345094322937949 : Int) = (27732183387500000000 : Int) * 1 * (2160291345094322937949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082F04AtanMagnitude) = N3.frac (27732183387500000000) (2160291345094322937949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082F04AtanReduced = N3.frac (27732183387500000000) (2160291345094322937949) := rfl
  have hInt14 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 2160291345094322937949 = (27732183387500000000 : Int) * 2160291345094322937949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082F04AtanMagnitude) = q11EdgeS001G010082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082F04AtanIndex_exact : atIdx q11EdgeS001G010082F04AtanReduced = q11EdgeS001G010082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G010082F04AtanReduced = N3.frac (27732183387500000000) (2160291345094322937949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2160291345094322937949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2160291345094322937948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 2160291345094322937949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1938433877994322937948 rfl
  have hBridge13 : q11EdgeS001G010082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082F04AtanIndex]
theorem q11EdgeS001G010082F04AtanRatio_exact : (q11EdgeS001G010082F04AtanReduced - (q11EdgeS001G010082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082F04AtanReduced * ((q11EdgeS001G010082F04AtanIndex : Rat) / 4)) = q11EdgeS001G010082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G010082F04AtanReduced = N3.frac (27732183387500000000) (2160291345094322937949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 2160291345094322937949) * (2160291345094322937949 : Int) = (27732183387500000000 : Int) * 2160291345094322937949 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082F04AtanReduced - ((q11EdgeS001G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (2160291345094322937949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2160291345094322937949 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082F04AtanReduced * ((q11EdgeS001G010082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082F04AtanReduced * ((q11EdgeS001G010082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (2160291345094322937949 : Int) = (27732183387500000000 : Int) * 2160291345094322937949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F04AtanReduced - ((q11EdgeS001G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F04AtanReduced * ((q11EdgeS001G010082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (2160291345094322937949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082F04AtanRatio = N3.frac (27732183387500000000) (2160291345094322937949) := rfl
  have hInt35 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2160291345094322937949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 2160291345094322937949 = (27732183387500000000 : Int) * 2160291345094322937949 := rfl
  have hBridge38 : ((q11EdgeS001G010082F04AtanReduced - ((q11EdgeS001G010082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F04AtanReduced * ((q11EdgeS001G010082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082F04AtanDown_exact : rdn q11EdgeS001G010082F04AtanRatio = q11EdgeS001G010082F04AtanDown := by
  have hBridge1 : q11EdgeS001G010082F04AtanRatio = N3.frac (27732183387500000000) (2160291345094322937949) := rfl
  have hInt2 : 0 < (2160291345094322937949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14114697152 : Int) * 2160291345094322937949 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2079581627562976978752 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((14114697152 : Int)+1) * 2160291345094322937949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80709717531345959196 rfl
  have hBridge5 : (rdn q11EdgeS001G010082F04AtanRatio) = N3.frac (14114697152) 1099511627776 := root129_rdn_cert (14114697152 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14114697152 : Int) * 17179869184 = (220542143 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082F04AtanRatio) = q11EdgeS001G010082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082F04AtanUp_exact : rup q11EdgeS001G010082F04AtanRatio = q11EdgeS001G010082F04AtanUp := by
  have hBridge1 : q11EdgeS001G010082F04AtanRatio = N3.frac (27732183387500000000) (2160291345094322937949) := rfl
  have hInt2 : 0 < (2160291345094322937949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14114697153 : Int)-1) * 2160291345094322937949 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2079581627562976978751 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (14114697153 : Int) * 2160291345094322937949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80709717531345959197 rfl
  have hBridge5 : (rup q11EdgeS001G010082F04AtanRatio) = N3.frac (14114697153) 1099511627776 := root129_rup_cert (14114697153 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F04AtanUp = N3.frac (14114697153) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14114697153 : Int) * 1099511627776 = (14114697153 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082F04AtanRatio) = q11EdgeS001G010082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082F04AtanH0 : Rat := ((7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS001G010082F04AtanH1 : Rat := ((8763909134480046050864167119712562715486075033486899511554376718247903242261915893563 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS001G010082F04AtanH2 : Rat := ((17815631968600924211076528833410891626921211022839775172862910533 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS001G010082F04AtanH3 : Rat := ((8623011071173798849715555283305642146706239 : Rat) / (693 * 2 ^ 136))
def q11EdgeS001G010082F04AtanH4 : Rat := ((3246189207441329792375 : Rat) / (99 * 2 ^ 68))
def q11EdgeS001G010082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F04AtanP1 : Rat := ((48638836839032449 : Rat) / (1 * 2 ^ 68))
def q11EdgeS001G010082F04AtanP2 : Rat := ((2365736449054020075154178474937601 : Rat) / (1 * 2 ^ 136))
def q11EdgeS001G010082F04AtanP3 : Rat := ((115066669149690484114489958508994503682416489214849 : Rat) / (1 * 2 ^ 204))
def q11EdgeS001G010082F04AtanP4 : Rat := ((5596708946382724122542836794141894463220498654814234459680843635201 : Rat) / (1 * 2 ^ 272))
def q11EdgeS001G010082F04AtanP5 : Rat := ((272217413278662525453311653633525828322072430885165573699957944680395259664757637249 : Rat) / (1 * 2 ^ 340))
def q11EdgeS001G010082F04AtanP6 : Rat := ((13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS001G010082F04AtanH6_exact : hsum (-q11EdgeS001G010082F04AtanDown ^ 2) 6 0 = q11EdgeS001G010082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge8 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (-48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082F04AtanH5_exact : hsum (-q11EdgeS001G010082F04AtanDown ^ 2) 5 1 = q11EdgeS001G010082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge8 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (-48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-48638836839032449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH6)) = q11EdgeS001G010082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F04AtanDown ^ 2) 5 0 q11EdgeS001G010082F04AtanH6 q11EdgeS001G010082F04AtanH5 q11EdgeS001G010082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_adf6479434f30f94 : q11EdgeS001G010082F04AtanH4 = N3.frac (3246189207441329792375) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanH4_exact : hsum (-q11EdgeS001G010082F04AtanDown ^ 2) 4 2 = q11EdgeS001G010082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge8 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (-48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F04AtanH4 = N3.frac (3246189207441329792375) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_adf6479434f30f94
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-48638836839032449 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-48638836839032449 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH5) = N3.frac (-48638836839032449) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-48638836839032449 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3246189207441329792375 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH5)) = N3.frac (3246189207441329792375) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3246189207441329792375 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3246189207441329792375 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH5)) = q11EdgeS001G010082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F04AtanDown ^ 2) 4 1 q11EdgeS001G010082F04AtanH5 q11EdgeS001G010082F04AtanH4 q11EdgeS001G010082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a3c0c7a4acaefe82 : q11EdgeS001G010082F04AtanH3 = N3.frac (8623011071173798849715555283305642146706239) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanH3_exact : hsum (-q11EdgeS001G010082F04AtanDown ^ 2) 3 3 = q11EdgeS001G010082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge8 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (-48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F04AtanH3 = N3.frac (8623011071173798849715555283305642146706239) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_a3c0c7a4acaefe82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F04AtanH4 = N3.frac (3246189207441329792375) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_adf6479434f30f94
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-48638836839032449 : Int) * (3246189207441329792375 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-157890867209366900030109635013057776375 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH4) = N3.frac (-157890867209366900030109635013057776375) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-157890867209366900030109635013057776375 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8623011071173798849715555283305642146706239 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH4)) = N3.frac (8623011071173798849715555283305642146706239) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8623011071173798849715555283305642146706239 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8623011071173798849715555283305642146706239 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH4)) = q11EdgeS001G010082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F04AtanDown ^ 2) 3 2 q11EdgeS001G010082F04AtanH4 q11EdgeS001G010082F04AtanH3 q11EdgeS001G010082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8317c2d8fa36c5ca : q11EdgeS001G010082F04AtanH2 = N3.frac (17815631968600924211076528833410891626921211022839775172862910533) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanH2_exact : hsum (-q11EdgeS001G010082F04AtanDown ^ 2) 2 4 = q11EdgeS001G010082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge8 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (-48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F04AtanH2 = N3.frac (17815631968600924211076528833410891626921211022839775172862910533) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_8317c2d8fa36c5ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F04AtanH3 = N3.frac (8623011071173798849715555283305642146706239) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_a3c0c7a4acaefe82
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-48638836839032449 : Int) * (8623011071173798849715555283305642146706239 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-419413228551992826549369293583861968995154444766356991749311 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH3) = N3.frac (-419413228551992826549369293583861968995154444766356991749311) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-419413228551992826549369293583861968995154444766356991749311 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17815631968600924211076528833410891626921211022839775172862910533 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH3)) = N3.frac (17815631968600924211076528833410891626921211022839775172862910533) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17815631968600924211076528833410891626921211022839775172862910533 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17815631968600924211076528833410891626921211022839775172862910533 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH3)) = q11EdgeS001G010082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F04AtanDown ^ 2) 2 3 q11EdgeS001G010082F04AtanH3 q11EdgeS001G010082F04AtanH2 q11EdgeS001G010082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_84db23ed2768e994 : q11EdgeS001G010082F04AtanH1 = N3.frac (8763909134480046050864167119712562715486075033486899511554376718247903242261915893563) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanH1_exact : hsum (-q11EdgeS001G010082F04AtanDown ^ 2) 1 5 = q11EdgeS001G010082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge8 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (-48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F04AtanH1 = N3.frac (8763909134480046050864167119712562715486075033486899511554376718247903242261915893563) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_84db23ed2768e994
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F04AtanH2 = N3.frac (17815631968600924211076528833410891626921211022839775172862910533) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_8317c2d8fa36c5ca
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-48638836839032449 : Int) * (17815631968600924211076528833410891626921211022839775172862910533 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-866531616505030823248905213860476591971447392870594093448802253793825753770885317 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH2) = N3.frac (-866531616505030823248905213860476591971447392870594093448802253793825753770885317) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-866531616505030823248905213860476591971447392870594093448802253793825753770885317 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8763909134480046050864167119712562715486075033486899511554376718247903242261915893563 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH2)) = N3.frac (8763909134480046050864167119712562715486075033486899511554376718247903242261915893563) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8763909134480046050864167119712562715486075033486899511554376718247903242261915893563 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8763909134480046050864167119712562715486075033486899511554376718247903242261915893563 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH2)) = q11EdgeS001G010082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F04AtanDown ^ 2) 1 4 q11EdgeS001G010082F04AtanH2 q11EdgeS001G010082F04AtanH1 q11EdgeS001G010082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_412f1a22168e1951 : q11EdgeS001G010082F04AtanH0 = N3.frac (7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanH0_exact : hsum (-q11EdgeS001G010082F04AtanDown ^ 2) 0 6 = q11EdgeS001G010082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge8 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (-48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F04AtanH0 = N3.frac (7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_412f1a22168e1951
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F04AtanH1 = N3.frac (8763909134480046050864167119712562715486075033486899511554376718247903242261915893563) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_84db23ed2768e994
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-48638836839032449 : Int) * (8763909134480046050864167119712562715486075033486899511554376718247903242261915893563 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-426266346464081049056693262501632409855949535077835574235243740877450467724366842662859804276187225787 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH1) = N3.frac (-426266346464081049056693262501632409855949535077835574235243740877450467724366842662859804276187225787) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-426266346464081049056693262501632409855949535077835574235243740877450467724366842662859804276187225787 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH1)) = N3.frac (7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F04AtanDown ^ 2)) * q11EdgeS001G010082F04AtanH1)) = q11EdgeS001G010082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F04AtanDown ^ 2) 0 5 q11EdgeS001G010082F04AtanH1 q11EdgeS001G010082F04AtanH0 q11EdgeS001G010082F04AtanH1_exact hBridge33
theorem q11EdgeS001G010082F04AtanP0_exact : (q11EdgeS001G010082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_29929faf64fe49b7 : q11EdgeS001G010082F04AtanP1 = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanP1_exact : (q11EdgeS001G010082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G010082F04AtanP1 = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_29929faf64fe49b7
  have hBridge2 : q11EdgeS001G010082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge10 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (48638836839032449 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F04AtanP0 * (q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48638836839032449 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (48638836839032449 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F04AtanP0 * (q11EdgeS001G010082F04AtanDown ^ 2)) = q11EdgeS001G010082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04AtanDown ^ 2) 0 q11EdgeS001G010082F04AtanP0 q11EdgeS001G010082F04AtanP1 q11EdgeS001G010082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3da4f7c4a403b0bd : q11EdgeS001G010082F04AtanP2 = N3.frac (2365736449054020075154178474937601) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanP2_exact : (q11EdgeS001G010082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G010082F04AtanP2 = N3.frac (2365736449054020075154178474937601) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_3da4f7c4a403b0bd
  have hBridge2 : q11EdgeS001G010082F04AtanP1 = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_29929faf64fe49b7
  have hBridge3 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge10 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48638836839032449 : Int) * (48638836839032449 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (2365736449054020075154178474937601 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F04AtanP1 * (q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (2365736449054020075154178474937601) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2365736449054020075154178474937601 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (2365736449054020075154178474937601 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F04AtanP1 * (q11EdgeS001G010082F04AtanDown ^ 2)) = q11EdgeS001G010082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04AtanDown ^ 2) 1 q11EdgeS001G010082F04AtanP1 q11EdgeS001G010082F04AtanP2 q11EdgeS001G010082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_52c6bb741a1fe6f1 : q11EdgeS001G010082F04AtanP3 = N3.frac (115066669149690484114489958508994503682416489214849) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanP3_exact : (q11EdgeS001G010082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G010082F04AtanP3 = N3.frac (115066669149690484114489958508994503682416489214849) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_52c6bb741a1fe6f1
  have hBridge2 : q11EdgeS001G010082F04AtanP2 = N3.frac (2365736449054020075154178474937601) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_3da4f7c4a403b0bd
  have hBridge3 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge10 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2365736449054020075154178474937601 : Int) * (48638836839032449 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (115066669149690484114489958508994503682416489214849 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F04AtanP2 * (q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (115066669149690484114489958508994503682416489214849) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (115066669149690484114489958508994503682416489214849 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (115066669149690484114489958508994503682416489214849 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F04AtanP2 * (q11EdgeS001G010082F04AtanDown ^ 2)) = q11EdgeS001G010082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04AtanDown ^ 2) 2 q11EdgeS001G010082F04AtanP2 q11EdgeS001G010082F04AtanP3 q11EdgeS001G010082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e957cc665c7c90ac : q11EdgeS001G010082F04AtanP4 = N3.frac (5596708946382724122542836794141894463220498654814234459680843635201) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanP4_exact : (q11EdgeS001G010082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G010082F04AtanP4 = N3.frac (5596708946382724122542836794141894463220498654814234459680843635201) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_e957cc665c7c90ac
  have hBridge2 : q11EdgeS001G010082F04AtanP3 = N3.frac (115066669149690484114489958508994503682416489214849) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_52c6bb741a1fe6f1
  have hBridge3 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge10 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (115066669149690484114489958508994503682416489214849 : Int) * (48638836839032449 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (5596708946382724122542836794141894463220498654814234459680843635201 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F04AtanP3 * (q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (5596708946382724122542836794141894463220498654814234459680843635201) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5596708946382724122542836794141894463220498654814234459680843635201 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (5596708946382724122542836794141894463220498654814234459680843635201 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F04AtanP3 * (q11EdgeS001G010082F04AtanDown ^ 2)) = q11EdgeS001G010082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04AtanDown ^ 2) 3 q11EdgeS001G010082F04AtanP3 q11EdgeS001G010082F04AtanP4 q11EdgeS001G010082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3eecc7c8bf210660 : q11EdgeS001G010082F04AtanP5 = N3.frac (272217413278662525453311653633525828322072430885165573699957944680395259664757637249) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanP5_exact : (q11EdgeS001G010082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G010082F04AtanP5 = N3.frac (272217413278662525453311653633525828322072430885165573699957944680395259664757637249) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_3eecc7c8bf210660
  have hBridge2 : q11EdgeS001G010082F04AtanP4 = N3.frac (5596708946382724122542836794141894463220498654814234459680843635201) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_e957cc665c7c90ac
  have hBridge3 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge10 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5596708946382724122542836794141894463220498654814234459680843635201 : Int) * (48638836839032449 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (272217413278662525453311653633525828322072430885165573699957944680395259664757637249 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F04AtanP4 * (q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (272217413278662525453311653633525828322072430885165573699957944680395259664757637249) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (272217413278662525453311653633525828322072430885165573699957944680395259664757637249 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (272217413278662525453311653633525828322072430885165573699957944680395259664757637249 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F04AtanP4 * (q11EdgeS001G010082F04AtanDown ^ 2)) = q11EdgeS001G010082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04AtanDown ^ 2) 4 q11EdgeS001G010082F04AtanP4 q11EdgeS001G010082F04AtanP5 q11EdgeS001G010082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3c5417cc428b8cf1 : q11EdgeS001G010082F04AtanP6 = N3.frac (13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanP6_exact : (q11EdgeS001G010082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G010082F04AtanP6 = N3.frac (13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_3c5417cc428b8cf1
  have hBridge2 : q11EdgeS001G010082F04AtanP5 = N3.frac (272217413278662525453311653633525828322072430885165573699957944680395259664757637249) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_3eecc7c8bf210660
  have hBridge3 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (220542143 : Int) * (220542143 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (48638836839032449 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F04AtanDown ^ 2) = (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanDown) := pow_two q11EdgeS001G010082F04AtanDown
  have hBridge10 : (q11EdgeS001G010082F04AtanDown ^ 2) = N3.frac (48638836839032449) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (272217413278662525453311653633525828322072430885165573699957944680395259664757637249 : Int) * (48638836839032449 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F04AtanP5 * (q11EdgeS001G010082F04AtanDown ^ 2)) = N3.frac (13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F04AtanP5 * (q11EdgeS001G010082F04AtanDown ^ 2)) = q11EdgeS001G010082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F04AtanDown ^ 2) 5 q11EdgeS001G010082F04AtanP5 q11EdgeS001G010082F04AtanP6 q11EdgeS001G010082F04AtanP5_exact hBridge19
def q11EdgeS001G010082F04AtanSeries : QI := ⟨((6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Rat) / (45045 * 2 ^ 442)), ((6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS001G010082F04AtanShifted : QI := ⟨((6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Rat) / (45045 * 2 ^ 442)), ((6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS001G010082F04AtanPositive : QI := ⟨((15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453 : Rat) / (859165191650390625 * 2 ^ 442)), ((15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS001G010082F04AtanValue : QI := ⟨((428248726073 : Rat) / 274877906944), ((856497452147 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_4c440a19e6f25537 : q11EdgeS001G010082F04AtanSeries.lo = N3.frac (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_debd2379c4fafa82 : q11EdgeS001G010082F04AtanSeries.hi = N3.frac (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanSeries_exact : atser q11EdgeS001G010082F04AtanRatio = q11EdgeS001G010082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082F04AtanRatio q11EdgeS001G010082F04AtanDown q11EdgeS001G010082F04AtanUp q11EdgeS001G010082F04AtanH0 q11EdgeS001G010082F04AtanP6 q11EdgeS001G010082F04AtanSeries
    q11EdgeS001G010082F04AtanDown_exact q11EdgeS001G010082F04AtanUp_exact q11EdgeS001G010082F04AtanH0_exact q11EdgeS001G010082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F04AtanDown = N3.frac (220542143) (17179869184) := rfl
  have hBridge5 : q11EdgeS001G010082F04AtanUp = N3.frac (14114697153) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082F04AtanH0 = N3.frac (7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_412f1a22168e1951
  have hBridge7 : q11EdgeS001G010082F04AtanP6 = N3.frac (13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_3c5417cc428b8cf1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (220542143 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220542143 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (220542143 : Int) * (7760289265299627508532480808907157791281645698382982802854226991098661383171533308902077654381842468938053 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (1711470824869075387833504102702758067328400858888114662073617737225340705875994092541145183049784878388009142867579 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanH0) = N3.frac (1711470824869075387833504102702758067328400858888114662073617737225340705875994092541145183049784878388009142867579) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (220542143 : Int) * (13240338349204331798510789353586778773898360387766895613001876750172522972210118702414121536482092801 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (2920052593578605679726613692661612927262456864104422142948732561504923836007949024914789637118213427457412543 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanP6) = N3.frac (2920052593578605679726613692661612927262456864104422142948732561504923836007949024914789637118213427457412543) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2920052593578605679726613692661612927262456864104422142948732561504923836007949024914789637118213427457412543 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (2920052593578605679726613692661612927262456864104422142948732561504923836007949024914789637118213427457412543 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanP6) / (13 : Rat)) = N3.frac (2920052593578605679726613692661612927262456864104422142948732561504923836007949024914789637118213427457412543) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((1711470824869075387833504102702758067328400858888114662073617737225340705875994092541145183049784878388009142867579 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (2920052593578605679726613692661612927262456864104422142948732561504923836007949024914789637118213427457412543 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanH0) - ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanP6) / (13 : Rat))) = N3.frac (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((1711470824869075387833504102702758067328400858888114662073617737225340705875994092541145183049784878388009142867579 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (2920052593578605679726613692661612927262456864104422142948732561504923836007949024914789637118213427457412543 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (6566781373563926174614369415803242798594445224775652238621910130356379859473857221301150963910321382677517146576071503535902511053655607 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanH0) + ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanP6) / (13 : Rat))) = N3.frac (6566781373563926174614369415803242798594445224775652238621910130356379859473857221301150963910321382677517146576071503535902511053655607) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14114697153 : Int) * 17179869184 - (220542143 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS001G010082F04AtanUp - q11EdgeS001G010082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6566781373563926174614369415803242798594445224775652238621910130356379859473857221301150963910321382677517146576071503535902511053655607 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanH0) + ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F04AtanUp - q11EdgeS001G010082F04AtanDown)) = N3.frac (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082F04AtanSeries.lo = N3.frac (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4c440a19e6f25537
  have hBridge52 : q11EdgeS001G010082F04AtanSeries.hi = N3.frac (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_debd2379c4fafa82
  have hInt53 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanH0) - ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanP6) / (13 : Rat))) = q11EdgeS001G010082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanH0) + ((q11EdgeS001G010082F04AtanDown * q11EdgeS001G010082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F04AtanUp - q11EdgeS001G010082F04AtanDown)) = q11EdgeS001G010082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f5d0cdd3b8a3c0cc : q11EdgeS001G010082F04AtanShifted.lo = N3.frac (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c8cc7468a7dea087 : q11EdgeS001G010082F04AtanShifted.hi = N3.frac (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanShifted_exact : atanS q11EdgeS001G010082F04AtanReduced = q11EdgeS001G010082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082F04AtanReduced q11EdgeS001G010082F04AtanRatio q11EdgeS001G010082F04AtanIndex q11EdgeS001G010082F04AtanSeries q11EdgeS001G010082F04AtanShifted
    q11EdgeS001G010082F04AtanIndex_exact q11EdgeS001G010082F04AtanRatio_exact q11EdgeS001G010082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F04AtanSeries.lo = N3.frac (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4c440a19e6f25537
  have hBridge5 : q11EdgeS001G010082F04AtanSeries.hi = N3.frac (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_debd2379c4fafa82
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082F04AtanSeries.lo) = N3.frac (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082F04AtanSeries.hi) = N3.frac (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082F04AtanShifted.lo = N3.frac (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f5d0cdd3b8a3c0cc
  have hBridge17 : q11EdgeS001G010082F04AtanShifted.hi = N3.frac (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c8cc7468a7dea087
  have hInt18 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082F04AtanSeries.lo) = q11EdgeS001G010082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082F04AtanSeries.hi) = q11EdgeS001G010082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1c48623f8d173625 : q11EdgeS001G010082F04AtanPositive.lo = N3.frac (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_82ffe29618822a6b : q11EdgeS001G010082F04AtanPositive.hi = N3.frac (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS001G010082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F04AtanPositive_exact : atanP q11EdgeS001G010082F04AtanMagnitude = q11EdgeS001G010082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082F04AtanMagnitude q11EdgeS001G010082F04AtanReduced q11EdgeS001G010082F04AtanShifted q11EdgeS001G010082F04AtanPositive
    q11EdgeS001G010082F04AtanReduced_exact q11EdgeS001G010082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F04AtanMagnitude = N3.frac (2160291345094322937949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (2160291345094322937949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2132559161706822937948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082F04AtanShifted.lo = N3.frac (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_f5d0cdd3b8a3c0cc
  have hBridge24 : q11EdgeS001G010082F04AtanShifted.hi = N3.frac (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c8cc7468a7dea087
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (6566781374029195957648068605487446315005947904292378628373879622898208062335351109836145410358690882431532381044192537061952154410143287 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453 : Int) * 100000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F04AtanShifted.hi) = N3.frac (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (6566781373563926174614349179838769298857084719342762093644324201530311615828406586584499734788137847590774487083886274316850231184732617 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571 : Int) * 200000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F04AtanShifted.lo) = N3.frac (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082F04AtanPositive.lo = N3.frac (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1c48623f8d173625
  have hBridge46 : q11EdgeS001G010082F04AtanPositive.hi = N3.frac (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_82ffe29618822a6b
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F04AtanShifted.hi) = q11EdgeS001G010082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F04AtanShifted.lo) = q11EdgeS001G010082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082F04AtanValue_exact : atanI q11EdgeS001G010082F04AtanArgument = q11EdgeS001G010082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082F04AtanArgument q11EdgeS001G010082F04AtanMagnitude q11EdgeS001G010082F04AtanPositive q11EdgeS001G010082F04AtanValue
    q11EdgeS001G010082F04AtanMagnitude_exact q11EdgeS001G010082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F04AtanArgument = N3.frac (2160291345094322937949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (2160291345094322937949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2160291345094322937949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F04AtanPositive.lo = N3.frac (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_1c48623f8d173625
  have hBridge10 : q11EdgeS001G010082F04AtanPositive.hi = N3.frac (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_82ffe29618822a6b
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1712994904292 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 113072646646745586302750474229339772435928540231207223421696327138643705949051158408360660626687071972167771468660026038450100667618473099884681494528 rfl
  have hInt13 : (15201659535556345759730528074784070215849867105618742474547231840466252857038281707895148612510214600795160720294608434390285732841940265107185785812453 : Int) * 1099511627776 < ((1712994904292 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9644341913640137644143317254264816901102689276980016028809104665735232607340355575172549270854638497980721845543560590604998410205981526900115318505471 rfl
  have hBridge14 : (rdn q11EdgeS001G010082F04AtanPositive.lo) = N3.frac (1712994904292) 1099511627776 := root129_rdn_cert (1712994904292 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1712994904294 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113072700289123795567797094688356613006657980565645592511503554496227715517360350427441803453419691177104671566162386534945523362741221083260540420095 rfl
  have hInt17 : (15201659535565220076624898480136481900529106706059110912157050544126129019657676689636626104038563357081945692428980132253956696491450882007236524460571 : Int) * 1099511627776 ≤ (1712994904294 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9644341859997759434878270633805800060531959836645577659719297438377648597772046383153468128027905878775784945446058230108502987510858778916739459579904 rfl
  have hBridge18 : (rup q11EdgeS001G010082F04AtanPositive.hi) = N3.frac (1712994904294) 1099511627776 := root129_rup_cert (1712994904294 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082F04AtanValue.lo = N3.frac (428248726073) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G010082F04AtanValue.hi = N3.frac (856497452147) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1712994904292 : Int) * 274877906944 = (428248726073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082F04AtanPositive.lo) = q11EdgeS001G010082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1712994904294 : Int) * 549755813888 = (856497452147 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082F04AtanPositive.hi) = q11EdgeS001G010082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082F04 : EV := ⟨⟨((3612486489199 : Rat) / 549755813888), ((7224972978627 : Rat) / 1099511627776)⟩, ⟨((4248459434719 : Rat) / 2199023255552), ((4248459434785 : Rat) / 2199023255552)⟩, ⟨((428248726073 : Rat) / 274877906944), ((856497452147 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G010082F04AtU_exact : edge q11EdgeS001G010082F04U q11EdgeS001G010082Y = q11EdgeS001G010082F04 := by
  refine q11Edge082_exact q11EdgeS001G010082F04U q11EdgeS001G010082Y q11EdgeS001G010082F04LogArgument q11EdgeS001G010082F04AtanArgument q11EdgeS001G010082F04LogValue q11EdgeS001G010082F04AtanValue q11EdgeS001G010082F04
    q11EdgeS001G010082F04LogArgument_exact q11EdgeS001G010082F04AtanArgument_exact q11EdgeS001G010082F04LogValue_exact q11EdgeS001G010082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F04U = N3.frac (2160291345094322937949) (312969296311169005000) := rfl
  have hBridge5 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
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
  have hInt17 : 0 < (312969296311169005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312969296311169004999 rfl
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (2160291345094322937949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2160291345094322937949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082F04LogValue.lo = N3.frac (4248459434719) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082F04LogValue.hi = N3.frac (4248459434785) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4248459434719 : Int) * (2199023255552 : Int) = (4248459434719 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.lo) = N3.frac (4248459434719) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4248459434785 : Int) * (2199023255552 : Int) = (4248459434785 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.hi) = N3.frac (4248459434785) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082F04AtanValue.lo = N3.frac (428248726073) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G010082F04AtanValue.hi = N3.frac (856497452147) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4248459434719 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049436179167 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.lo) - (1 : Rat)) = N3.frac (2049436179167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2160291345094322937949 : Int) * (2049436179167 : Int) * (688226760862005409793976565760000 : Int) = (4427379240177648251173004587508483 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.lo) - (1 : Rat))) = N3.frac (4427379240177648251173004587508483) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (428248726073 : Int) * (537677156923441726401544192 : Int) = (74226701293248054451796875 : Int) * 62593859262233801 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082F04AtanValue.lo) = N3.frac (74226701293248054451796875) (537677156923441726401544192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4427379240177648251173004587508483 : Int) * 537677156923441726401544192 + (74226701293248054451796875 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (4522389417833005760871304587508483 : Int) * 688226760862005409793976565760000 * 537677156923441726401544192 := rfl
  have hBridge57 : ((q11EdgeS001G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F04AtanValue.lo)) = N3.frac (4522389417833005760871304587508483) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4248459434785 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2049436179233 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.hi) - (1 : Rat)) = N3.frac (2049436179233) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2160291345094322937949 : Int) * (2049436179233 : Int) * (688226760862005409793976565760000 : Int) = (4427379240320227479949229901413117 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.hi) - (1 : Rat))) = N3.frac (4427379240320227479949229901413117) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (856497452147 : Int) * (1075354313846883452803088384 : Int) = (148453402586669435049765625 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082F04AtanValue.hi) = N3.frac (148453402586669435049765625) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4427379240320227479949229901413117 : Int) * 1075354313846883452803088384 + (148453402586669435049765625 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (4522389417975695918381079901413117 : Int) * 688226760862005409793976565760000 * 1075354313846883452803088384 := rfl
  have hBridge77 : ((q11EdgeS001G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F04AtanValue.hi)) = N3.frac (4522389417975695918381079901413117) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7224972978398 : Int) * 688226760862005409793976565760000 ≤ (4522389417833005760871304587508483 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153843200018127180905673085943808 rfl
  have hInt80 : (4522389417833005760871304587508483 : Int) * 1099511627776 < ((7224972978398 : Int)+1) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 534383560843878228888303479816191 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F04AtanValue.lo))) = N3.frac (7224972978398) 1099511627776 := root129_rdn_cert (7224972978398 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7224972978627 : Int)-1) * 688226760862005409793976565760000 < (4522389417975695918381079901413117 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127629074667779771184511862177791 rfl
  have hInt84 : (4522389417975695918381079901413117 : Int) * 1099511627776 ≤ (7224972978627 : Int) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 560597686194225638609464703582208 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F04AtanValue.hi))) = N3.frac (7224972978627) 1099511627776 := root129_rup_cert (7224972978627 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082F04.g.lo = N3.frac (3612486489199) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7224972978398 : Int) * 549755813888 = (3612486489199 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F04AtanValue.lo))) = q11EdgeS001G010082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082F04.g.hi = N3.frac (7224972978627) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7224972978627 : Int) * 1099511627776 = (7224972978627 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F04AtanValue.hi))) = q11EdgeS001G010082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082F04.l.lo = N3.frac (4248459434719) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4248459434719 : Int) * 2199023255552 = (4248459434719 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.lo) = q11EdgeS001G010082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082F04.l.hi = N3.frac (4248459434785) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4248459434785 : Int) * 2199023255552 = (4248459434785 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F04LogValue.hi) = q11EdgeS001G010082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082F04.a.lo = N3.frac (428248726073) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428248726073 : Int) * 274877906944 = (428248726073 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G010082F04AtanValue.lo = q11EdgeS001G010082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082F04.a.hi = N3.frac (856497452147) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (856497452147 : Int) * 549755813888 = (856497452147 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G010082F04AtanValue.hi = q11EdgeS001G010082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082F04_exact : edge (q11EdgeS001G010082X + frequencyEdge 4) q11EdgeS001G010082Y = q11EdgeS001G010082F04 := by
  rw [q11EdgeS001G010082F04U_exact]
  exact q11EdgeS001G010082F04AtU_exact

end Li2Lean.P0.Q11Data
end
