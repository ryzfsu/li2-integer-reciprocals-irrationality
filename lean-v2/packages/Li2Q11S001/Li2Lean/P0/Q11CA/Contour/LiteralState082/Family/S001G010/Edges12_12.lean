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
def q11EdgeS001G010082F03U : Rat := ((1847322048783153932949 : Rat) / 312969296311169005000)
def q11EdgeS001G010082F03LogArgument : Rat := ((3413367825915827290217689051797486787836601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082F03AtanArgument : Rat := ((1847322048783153932949 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082F03U_exact : q11EdgeS001G010082X + frequencyEdge 3 = q11EdgeS001G010082F03U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 2 + (7 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (1847322048783153932949 : Int) * 312969296311169005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G010082X + frequencyEdge 3) = N3.frac (1847322048783153932949) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082F03U = N3.frac (1847322048783153932949) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1847322048783153932949 : Int) * 312969296311169005000 = (1847322048783153932949 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X + frequencyEdge 3) = q11EdgeS001G010082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082F03LogArgument_exact : q11EdgeS001G010082F03U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082F03LogArgument := by
  have hBridge1 : q11EdgeS001G010082F03U = N3.frac (1847322048783153932949) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1847322048783153932949 : Int) * (1847322048783153932949 : Int) * (97949780433508304960567109672690025000000 : Int) = (3412598751920389359242532801797486787836601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082F03U * q11EdgeS001G010082F03U) = N3.frac (3412598751920389359242532801797486787836601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03U ^ 2) = (q11EdgeS001G010082F03U * q11EdgeS001G010082F03U) := pow_two q11EdgeS001G010082F03U
  have hBridge8 : (q11EdgeS001G010082F03U ^ 2) = N3.frac (3412598751920389359242532801797486787836601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3412598751920389359242532801797486787836601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (3413367825915827290217689051797486787836601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082F03U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (3413367825915827290217689051797486787836601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082F03LogArgument = N3.frac (3413367825915827290217689051797486787836601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3413367825915827290217689051797486787836601 : Int) * 97949780433508304960567109672690025000000 = (3413367825915827290217689051797486787836601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082F03U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082F03AtanArgument_exact : q11EdgeS001G010082F03U / q11EdgeS001G010082Y = q11EdgeS001G010082F03AtanArgument := by
  have hBridge1 : q11EdgeS001G010082F03U = N3.frac (1847322048783153932949) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1847322048783153932949 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (1847322048783153932949 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082F03U / q11EdgeS001G010082Y) = N3.frac (1847322048783153932949) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082F03AtanArgument = N3.frac (1847322048783153932949) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1847322048783153932949 : Int) * 27732183387500000000 = (1847322048783153932949 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082F03U / q11EdgeS001G010082Y) = q11EdgeS001G010082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082F03LogK : Int := 5
def q11EdgeS001G010082F03LogDown : Rat := ((1197373030681 : Rat) / 1099511627776)
def q11EdgeS001G010082F03LogUp : Rat := ((598686515341 : Rat) / 549755813888)
def q11EdgeS001G010082F03LogY : Rat := ((97861402905 : Rat) / 2296884658457)
theorem q11EdgeS001G010082F03LogK_exact : logRed q11EdgeS001G010082F03LogArgument = q11EdgeS001G010082F03LogK := by
  have hBridge1 : q11EdgeS001G010082F03LogArgument = N3.frac (3413367825915827290217689051797486787836601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36418867105887868881993151259913059276599 : Int) * 3413367825915827290217689051797486787836601 + (1269129840673083554337074673216963063316451 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082F03LogArgument.num = (3413367825915827290217689051797486787836601 : Int) ∧ q11EdgeS001G010082F03LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-36418867105887868881993151259913059276599) (1269129840673083554337074673216963063316451) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3413367825915827290217689051797486787836601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3413367825915827290217689051797486787836601 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3413367825915827290217689051797486787836601 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (3413367825915827290217689051797486787836601 : Int) * 1 * (3134392973872265758738147509526080800000000 : Int) = (3413367825915827290217689051797486787836601 : Int) * 97949780433508304960567109672690025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082F03LogArgument / pow2z (5 : Int)) = N3.frac (3413367825915827290217689051797486787836601) (3134392973872265758738147509526080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3134392973872265758738147509526080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3134392973872265758738147509526080799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3413367825915827290217689051797486787836601 : Int) * 3 ≤ (4 : Int) * 3134392973872265758738147509526080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2297468417741581164299522882711862836490197 rfl
  have hBridge42 : (q11EdgeS001G010082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3134392973872265758738147509526080800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3134392973872265758738147509526080799999999 rfl
  have hInt45 : (2 : Int) * 3134392973872265758738147509526080800000000 ≤ (3413367825915827290217689051797486787836601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3971317530002950353176772136340298763509803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G010082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G010082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3413367825915827290217689051797486787836601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G010082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS001G010082F03LogDown_exact : rdn (q11EdgeS001G010082F03LogArgument / pow2z q11EdgeS001G010082F03LogK) = q11EdgeS001G010082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogArgument = N3.frac (3413367825915827290217689051797486787836601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3134392973872265758738147509526080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3413367825915827290217689051797486787836601 : Int) * 1 * (3134392973872265758738147509526080800000000 : Int) = (3413367825915827290217689051797486787836601 : Int) * 97949780433508304960567109672690025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F03LogArgument / pow2z q11EdgeS001G010082F03LogK) = N3.frac (3413367825915827290217689051797486787836601) (3134392973872265758738147509526080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3134392973872265758738147509526080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1197373030681 : Int) * 3134392973872265758738147509526080800000000 ≤ (3413367825915827290217689051797486787836601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 270162116376808961992991291989698221029376 rfl
  have hInt18 : (3413367825915827290217689051797486787836601 : Int) * 1099511627776 < ((1197373030681 : Int)+1) * 3134392973872265758738147509526080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2864230857495456796745156217536382578970623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082F03LogArgument / pow2z q11EdgeS001G010082F03LogK)) = N3.frac (1197373030681) 1099511627776 := root129_rdn_cert (1197373030681 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F03LogDown = N3.frac (1197373030681) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197373030681 : Int) * 1099511627776 = (1197373030681 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082F03LogArgument / pow2z q11EdgeS001G010082F03LogK)) = q11EdgeS001G010082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F03LogUp_exact : rup (q11EdgeS001G010082F03LogArgument / pow2z q11EdgeS001G010082F03LogK) = q11EdgeS001G010082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G010082F03LogK]
  have hBridge8 : pow2z q11EdgeS001G010082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogArgument = N3.frac (3413367825915827290217689051797486787836601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3134392973872265758738147509526080800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3413367825915827290217689051797486787836601 : Int) * 1 * (3134392973872265758738147509526080800000000 : Int) = (3413367825915827290217689051797486787836601 : Int) * 97949780433508304960567109672690025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F03LogArgument / pow2z q11EdgeS001G010082F03LogK) = N3.frac (3413367825915827290217689051797486787836601) (3134392973872265758738147509526080800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3134392973872265758738147509526080800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1197373030682 : Int)-1) * 3134392973872265758738147509526080800000000 < (3413367825915827290217689051797486787836601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 270162116376808961992991291989698221029375 rfl
  have hInt18 : (3413367825915827290217689051797486787836601 : Int) * 1099511627776 ≤ (1197373030682 : Int) * 3134392973872265758738147509526080800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2864230857495456796745156217536382578970624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082F03LogArgument / pow2z q11EdgeS001G010082F03LogK)) = N3.frac (1197373030682) 1099511627776 := root129_rup_cert (1197373030682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082F03LogUp = N3.frac (598686515341) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1197373030682 : Int) * 549755813888 = (598686515341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082F03LogArgument / pow2z q11EdgeS001G010082F03LogK)) = q11EdgeS001G010082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082F03LogY_exact : logCoordinate q11EdgeS001G010082F03LogDown = q11EdgeS001G010082F03LogY := by
  have hBridge1 : q11EdgeS001G010082F03LogDown = N3.frac (1197373030681) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1197373030681 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (97861402905 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082F03LogDown - (1 : Rat)) = N3.frac (97861402905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1197373030681 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2296884658457 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082F03LogDown + (1 : Rat)) = N3.frac (2296884658457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97861402905 : Int) * 1099511627776 * (2296884658457 : Int) = (97861402905 : Int) * 1099511627776 * (2296884658457 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082F03LogDown - (1 : Rat)) / (q11EdgeS001G010082F03LogDown + (1 : Rat))) = N3.frac (97861402905) (2296884658457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082F03LogDown = ((q11EdgeS001G010082F03LogDown - (1 : Rat)) / (q11EdgeS001G010082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082F03LogDown = N3.frac (97861402905) (2296884658457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt23 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97861402905 : Int) * 2296884658457 = (97861402905 : Int) * 2296884658457 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082F03LogDown = q11EdgeS001G010082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082F03LogH0 : Rat := ((44982910429716245998610180417231724356492737494879618467531484227444571004898579880304308101134073323197595414419371264196164 : Rat) / 44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739)
def q11EdgeS001G010082F03LogH1 : Rat := ((8530599595881343281852497186408930393954707232575294088646063150178260540176986556183098148617760171 : Rat) / 25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833)
def q11EdgeS001G010082F03LogH2 : Rat := ((1617302870259730074214279017330113582784092445617265941418096214094219989664 : Rat) / 8076027914872290965991926290175258575578118181709747178988465735431865102695)
def q11EdgeS001G010082F03LogH3 : Rat := ((306593600011342347995782810827620342532503903041111 : Rat) / 2143124855226351392893211045125964132208327504021677)
def q11EdgeS001G010082F03LogH4 : Rat := ((58118662164413237639780564 : Rat) / 522292234291257824620464051)
def q11EdgeS001G010082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F03LogP1 : Rat := ((9576854178534742439025 : Rat) / 5275679134255129541620849)
def q11EdgeS001G010082F03LogP2 : Rat := ((91716135956918356406946912468994405842950625 : Rat) / 27832790327614953154457286300337196522186071480801)
def q11EdgeS001G010082F03LogP3 : Rat := ((878352059878074099800313631130734398483052558148501378315148140625 : Rat) / 146836871179496199381671387094095610465056694212904494163426649735124820049)
def q11EdgeS001G010082F03LogP4 : Rat := ((8411849594867932236088056752251625564891541834582357154427780336422279343072006187890625 : Rat) / 774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601)
def q11EdgeS001G010082F03LogP5 : Rat := ((80559056941816737162471924890386240790794826950472978489687272071124321334297622513606384363393775232431640625 : Rat) / 4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249)
def q11EdgeS001G010082F03LogP6 : Rat := ((771502341092055868799368058239025256965009206596194713656914404842701402604594503729198316986226175817198687913218913039394775390625 : Rat) / 21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401)
theorem q11EdgeS001G010082F03LogH6_exact : hsum (q11EdgeS001G010082F03LogY ^ 2) 6 0 = q11EdgeS001G010082F03LogH6 := by
  have hBridge1 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt2 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge6 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge8 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082F03LogH5_exact : hsum (q11EdgeS001G010082F03LogY ^ 2) 5 1 = q11EdgeS001G010082F03LogH5 := by
  have hBridge1 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt2 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge6 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge8 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9576854178534742439025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5275679134255129541620849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH6)) = q11EdgeS001G010082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 5 0 q11EdgeS001G010082F03LogH6 q11EdgeS001G010082F03LogH5 q11EdgeS001G010082F03LogH6_exact hBridge32
theorem q11EdgeS001G010082F03LogH4_exact : hsum (q11EdgeS001G010082F03LogY ^ 2) 4 2 = q11EdgeS001G010082F03LogH4 := by
  have hBridge1 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt2 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge6 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge8 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogH4 = N3.frac (58118662164413237639780564) (522292234291257824620464051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (58032470476806424957829339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9576854178534742439025 : Int) * (1 : Int) * (58032470476806424957829339 : Int) = (9576854178534742439025 : Int) * 5275679134255129541620849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH5) = N3.frac (9576854178534742439025) (58032470476806424957829339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (58032470476806424957829339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (522292234291257824620464051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 58032470476806424957829339 + (9576854178534742439025 : Int) * 9) * (522292234291257824620464051 : Int) = (58118662164413237639780564 : Int) * 9 * 58032470476806424957829339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH5)) = N3.frac (58118662164413237639780564) (522292234291257824620464051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (522292234291257824620464051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (522292234291257824620464051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58118662164413237639780564 : Int) * 522292234291257824620464051 = (58118662164413237639780564 : Int) * 522292234291257824620464051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH5)) = q11EdgeS001G010082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 4 1 q11EdgeS001G010082F03LogH5 q11EdgeS001G010082F03LogH4 q11EdgeS001G010082F03LogH5_exact hBridge32
theorem q11EdgeS001G010082F03LogH3_exact : hsum (q11EdgeS001G010082F03LogY ^ 2) 3 3 = q11EdgeS001G010082F03LogH3 := by
  have hBridge1 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt2 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge6 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge8 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogH3 = N3.frac (306593600011342347995782810827620342532503903041111) (2143124855226351392893211045125964132208327504021677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F03LogH4 = N3.frac (58118662164413237639780564) (522292234291257824620464051) := rfl
  have hInt19 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (522292234291257824620464051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (306160693603764484699030149303709161744046786288811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9576854178534742439025 : Int) * (58118662164413237639780564 : Int) * (306160693603764484699030149303709161744046786288811 : Int) = (61843772511123328107523074844454398351016678900 : Int) * 5275679134255129541620849 * 522292234291257824620464051 := rfl
  have hBridge23 : ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH4) = N3.frac (61843772511123328107523074844454398351016678900) (306160693603764484699030149303709161744046786288811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (306160693603764484699030149303709161744046786288811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2143124855226351392893211045125964132208327504021677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 306160693603764484699030149303709161744046786288811 + (61843772511123328107523074844454398351016678900 : Int) * 7) * (2143124855226351392893211045125964132208327504021677 : Int) = (306593600011342347995782810827620342532503903041111 : Int) * 7 * 306160693603764484699030149303709161744046786288811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH4)) = N3.frac (306593600011342347995782810827620342532503903041111) (2143124855226351392893211045125964132208327504021677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2143124855226351392893211045125964132208327504021677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2143124855226351392893211045125964132208327504021677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306593600011342347995782810827620342532503903041111 : Int) * 2143124855226351392893211045125964132208327504021677 = (306593600011342347995782810827620342532503903041111 : Int) * 2143124855226351392893211045125964132208327504021677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH4)) = q11EdgeS001G010082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 3 2 q11EdgeS001G010082F03LogH4 q11EdgeS001G010082F03LogH3 q11EdgeS001G010082F03LogH4_exact hBridge32
theorem q11EdgeS001G010082F03LogH2_exact : hsum (q11EdgeS001G010082F03LogY ^ 2) 2 4 = q11EdgeS001G010082F03LogH2 := by
  have hBridge1 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt2 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge6 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge8 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogH2 = N3.frac (1617302870259730074214279017330113582784092445617265941418096214094219989664) (8076027914872290965991926290175258575578118181709747178988465735431865102695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F03LogH3 = N3.frac (306593600011342347995782810827620342532503903041111) (2143124855226351392893211045125964132208327504021677) := rfl
  have hInt19 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2143124855226351392893211045125964132208327504021677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1615205582974458193198385258035051715115623636341949435797693147086373020539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9576854178534742439025 : Int) * (306593600011342347995782810827620342532503903041111 : Int) * (1615205582974458193198385258035051715115623636341949435797693147086373020539 : Int) = (419457457054376203178751859012373533693761855063301124080613401569393825 : Int) * 5275679134255129541620849 * 2143124855226351392893211045125964132208327504021677 := rfl
  have hBridge23 : ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH3) = N3.frac (419457457054376203178751859012373533693761855063301124080613401569393825) (1615205582974458193198385258035051715115623636341949435797693147086373020539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1615205582974458193198385258035051715115623636341949435797693147086373020539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8076027914872290965991926290175258575578118181709747178988465735431865102695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1615205582974458193198385258035051715115623636341949435797693147086373020539 + (419457457054376203178751859012373533693761855063301124080613401569393825 : Int) * 5) * (8076027914872290965991926290175258575578118181709747178988465735431865102695 : Int) = (1617302870259730074214279017330113582784092445617265941418096214094219989664 : Int) * 5 * 1615205582974458193198385258035051715115623636341949435797693147086373020539 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH3)) = N3.frac (1617302870259730074214279017330113582784092445617265941418096214094219989664) (8076027914872290965991926290175258575578118181709747178988465735431865102695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8076027914872290965991926290175258575578118181709747178988465735431865102695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8076027914872290965991926290175258575578118181709747178988465735431865102695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1617302870259730074214279017330113582784092445617265941418096214094219989664 : Int) * 8076027914872290965991926290175258575578118181709747178988465735431865102695 = (1617302870259730074214279017330113582784092445617265941418096214094219989664 : Int) * 8076027914872290965991926290175258575578118181709747178988465735431865102695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH3)) = q11EdgeS001G010082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 2 3 q11EdgeS001G010082F03LogH3 q11EdgeS001G010082F03LogH2 q11EdgeS001G010082F03LogH3_exact hBridge32
theorem q11EdgeS001G010082F03LogH1_exact : hsum (q11EdgeS001G010082F03LogY ^ 2) 1 5 = q11EdgeS001G010082F03LogH1 := by
  have hBridge1 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt2 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge6 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge8 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogH1 = N3.frac (8530599595881343281852497186408930393954707232575294088646063150178260540176986556183098148617760171) (25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F03LogH2 = N3.frac (1617302870259730074214279017330113582784092445617265941418096214094219989664) (8076027914872290965991926290175258575578118181709747178988465735431865102695) := rfl
  have hInt19 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8076027914872290965991926290175258575578118181709747178988465735431865102695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8521306391630741404819771532847230921659081610700942369867454679017908426938709561986326246027617611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9576854178534742439025 : Int) * (1617302870259730074214279017330113582784092445617265941418096214094219989664 : Int) * (8521306391630741404819771532847230921659081610700942369867454679017908426938709561986326246027617611 : Int) = (3097734750200625677575217853899824098541873958117239592869490386784037746092331398923967530047520 : Int) * 5275679134255129541620849 * 8076027914872290965991926290175258575578118181709747178988465735431865102695 := rfl
  have hBridge23 : ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH2) = N3.frac (3097734750200625677575217853899824098541873958117239592869490386784037746092331398923967530047520) (8521306391630741404819771532847230921659081610700942369867454679017908426938709561986326246027617611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8521306391630741404819771532847230921659081610700942369867454679017908426938709561986326246027617611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8521306391630741404819771532847230921659081610700942369867454679017908426938709561986326246027617611 + (3097734750200625677575217853899824098541873958117239592869490386784037746092331398923967530047520 : Int) * 3) * (25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833 : Int) = (8530599595881343281852497186408930393954707232575294088646063150178260540176986556183098148617760171 : Int) * 3 * 8521306391630741404819771532847230921659081610700942369867454679017908426938709561986326246027617611 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH2)) = N3.frac (8530599595881343281852497186408930393954707232575294088646063150178260540176986556183098148617760171) (25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8530599595881343281852497186408930393954707232575294088646063150178260540176986556183098148617760171 : Int) * 25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833 = (8530599595881343281852497186408930393954707232575294088646063150178260540176986556183098148617760171 : Int) * 25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH2)) = q11EdgeS001G010082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 1 4 q11EdgeS001G010082F03LogH2 q11EdgeS001G010082F03LogH1 q11EdgeS001G010082F03LogH2_exact hBridge32
theorem q11EdgeS001G010082F03LogH0_exact : hsum (q11EdgeS001G010082F03LogY ^ 2) 0 6 = q11EdgeS001G010082F03LogH0 := by
  have hBridge1 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt2 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge6 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge8 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082F03LogH0 = N3.frac (44982910429716245998610180417231724356492737494879618467531484227444571004898579880304308101134073323197595414419371264196164) (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082F03LogH1 = N3.frac (8530599595881343281852497186408930393954707232575294088646063150178260540176986556183098148617760171) (25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833) := rfl
  have hInt19 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9576854178534742439025 : Int) * (8530599595881343281852497186408930393954707232575294088646063150178260540176986556183098148617760171 : Int) * (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 : Int) = (27232102795074342545102862703474904075201195140986772384451957645318592089285669488272697011267348839038722481424347024425 : Int) * 5275679134255129541620849 * 25563919174892224214459314598541692764977244832102827109602364037053725280816128685958978738082852833 := rfl
  have hBridge23 : ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH1) = N3.frac (27232102795074342545102862703474904075201195140986772384451957645318592089285669488272697011267348839038722481424347024425) (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 + (27232102795074342545102862703474904075201195140986772384451957645318592089285669488272697011267348839038722481424347024425 : Int) * 1) * (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 : Int) = (44982910429716245998610180417231724356492737494879618467531484227444571004898579880304308101134073323197595414419371264196164 : Int) * 1 * 44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH1)) = N3.frac (44982910429716245998610180417231724356492737494879618467531484227444571004898579880304308101134073323197595414419371264196164) (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44982910429716245998610180417231724356492737494879618467531484227444571004898579880304308101134073323197595414419371264196164 : Int) * 44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 = (44982910429716245998610180417231724356492737494879618467531484227444571004898579880304308101134073323197595414419371264196164 : Int) * 44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082F03LogY ^ 2) * q11EdgeS001G010082F03LogH1)) = q11EdgeS001G010082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 0 5 q11EdgeS001G010082F03LogH1 q11EdgeS001G010082F03LogH0 q11EdgeS001G010082F03LogH1_exact hBridge32
theorem q11EdgeS001G010082F03LogP0_exact : (q11EdgeS001G010082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F03LogP0 := by
  have hBridge1 : q11EdgeS001G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082F03LogP1_exact : (q11EdgeS001G010082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F03LogP1 := by
  have hBridge1 : q11EdgeS001G010082F03LogP1 = N3.frac (9576854178534742439025) (5275679134255129541620849) := rfl
  have hBridge2 : q11EdgeS001G010082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt4 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge8 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge10 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9576854178534742439025 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 1 * 5275679134255129541620849 := rfl
  have hBridge15 : (q11EdgeS001G010082F03LogP0 * (q11EdgeS001G010082F03LogY ^ 2)) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9576854178534742439025 : Int) * 5275679134255129541620849 = (9576854178534742439025 : Int) * 5275679134255129541620849 := rfl
  have hBridge19 : (q11EdgeS001G010082F03LogP0 * (q11EdgeS001G010082F03LogY ^ 2)) = q11EdgeS001G010082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 0 q11EdgeS001G010082F03LogP0 q11EdgeS001G010082F03LogP1 q11EdgeS001G010082F03LogP0_exact hBridge19
theorem q11EdgeS001G010082F03LogP2_exact : (q11EdgeS001G010082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F03LogP2 := by
  have hBridge1 : q11EdgeS001G010082F03LogP2 = N3.frac (91716135956918356406946912468994405842950625) (27832790327614953154457286300337196522186071480801) := rfl
  have hBridge2 : q11EdgeS001G010082F03LogP1 = N3.frac (9576854178534742439025) (5275679134255129541620849) := rfl
  have hBridge3 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt4 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge8 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge10 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge9.trans hBridge8
  have hInt11 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27832790327614953154457286300337196522186071480801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9576854178534742439025 : Int) * (9576854178534742439025 : Int) * (27832790327614953154457286300337196522186071480801 : Int) = (91716135956918356406946912468994405842950625 : Int) * 5275679134255129541620849 * 5275679134255129541620849 := rfl
  have hBridge15 : (q11EdgeS001G010082F03LogP1 * (q11EdgeS001G010082F03LogY ^ 2)) = N3.frac (91716135956918356406946912468994405842950625) (27832790327614953154457286300337196522186071480801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27832790327614953154457286300337196522186071480801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27832790327614953154457286300337196522186071480801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91716135956918356406946912468994405842950625 : Int) * 27832790327614953154457286300337196522186071480801 = (91716135956918356406946912468994405842950625 : Int) * 27832790327614953154457286300337196522186071480801 := rfl
  have hBridge19 : (q11EdgeS001G010082F03LogP1 * (q11EdgeS001G010082F03LogY ^ 2)) = q11EdgeS001G010082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 1 q11EdgeS001G010082F03LogP1 q11EdgeS001G010082F03LogP2 q11EdgeS001G010082F03LogP1_exact hBridge19
theorem q11EdgeS001G010082F03LogP3_exact : (q11EdgeS001G010082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F03LogP3 := by
  have hBridge1 : q11EdgeS001G010082F03LogP3 = N3.frac (878352059878074099800313631130734398483052558148501378315148140625) (146836871179496199381671387094095610465056694212904494163426649735124820049) := rfl
  have hBridge2 : q11EdgeS001G010082F03LogP2 = N3.frac (91716135956918356406946912468994405842950625) (27832790327614953154457286300337196522186071480801) := rfl
  have hBridge3 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt4 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge8 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge10 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge9.trans hBridge8
  have hInt11 : (27832790327614953154457286300337196522186071480801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146836871179496199381671387094095610465056694212904494163426649735124820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91716135956918356406946912468994405842950625 : Int) * (9576854178534742439025 : Int) * (146836871179496199381671387094095610465056694212904494163426649735124820049 : Int) = (878352059878074099800313631130734398483052558148501378315148140625 : Int) * 27832790327614953154457286300337196522186071480801 * 5275679134255129541620849 := rfl
  have hBridge15 : (q11EdgeS001G010082F03LogP2 * (q11EdgeS001G010082F03LogY ^ 2)) = N3.frac (878352059878074099800313631130734398483052558148501378315148140625) (146836871179496199381671387094095610465056694212904494163426649735124820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146836871179496199381671387094095610465056694212904494163426649735124820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146836871179496199381671387094095610465056694212904494163426649735124820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (878352059878074099800313631130734398483052558148501378315148140625 : Int) * 146836871179496199381671387094095610465056694212904494163426649735124820049 = (878352059878074099800313631130734398483052558148501378315148140625 : Int) * 146836871179496199381671387094095610465056694212904494163426649735124820049 := rfl
  have hBridge19 : (q11EdgeS001G010082F03LogP2 * (q11EdgeS001G010082F03LogY ^ 2)) = q11EdgeS001G010082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 2 q11EdgeS001G010082F03LogP2 q11EdgeS001G010082F03LogP3 q11EdgeS001G010082F03LogP2_exact hBridge19
theorem q11EdgeS001G010082F03LogP4_exact : (q11EdgeS001G010082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F03LogP4 := by
  have hBridge1 : q11EdgeS001G010082F03LogP4 = N3.frac (8411849594867932236088056752251625564891541834582357154427780336422279343072006187890625) (774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601) := rfl
  have hBridge2 : q11EdgeS001G010082F03LogP3 = N3.frac (878352059878074099800313631130734398483052558148501378315148140625) (146836871179496199381671387094095610465056694212904494163426649735124820049) := rfl
  have hBridge3 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt4 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge8 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge10 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge9.trans hBridge8
  have hInt11 : (146836871179496199381671387094095610465056694212904494163426649735124820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (878352059878074099800313631130734398483052558148501378315148140625 : Int) * (9576854178534742439025 : Int) * (774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601 : Int) = (8411849594867932236088056752251625564891541834582357154427780336422279343072006187890625 : Int) * 146836871179496199381671387094095610465056694212904494163426649735124820049 * 5275679134255129541620849 := rfl
  have hBridge15 : (q11EdgeS001G010082F03LogP3 * (q11EdgeS001G010082F03LogY ^ 2)) = N3.frac (8411849594867932236088056752251625564891541834582357154427780336422279343072006187890625) (774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8411849594867932236088056752251625564891541834582357154427780336422279343072006187890625 : Int) * 774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601 = (8411849594867932236088056752251625564891541834582357154427780336422279343072006187890625 : Int) * 774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601 := rfl
  have hBridge19 : (q11EdgeS001G010082F03LogP3 * (q11EdgeS001G010082F03LogY ^ 2)) = q11EdgeS001G010082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 3 q11EdgeS001G010082F03LogP3 q11EdgeS001G010082F03LogP4 q11EdgeS001G010082F03LogP3_exact hBridge19
theorem q11EdgeS001G010082F03LogP5_exact : (q11EdgeS001G010082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F03LogP5 := by
  have hBridge1 : q11EdgeS001G010082F03LogP5 = N3.frac (80559056941816737162471924890386240790794826950472978489687272071124321334297622513606384363393775232431640625) (4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249) := rfl
  have hBridge2 : q11EdgeS001G010082F03LogP4 = N3.frac (8411849594867932236088056752251625564891541834582357154427780336422279343072006187890625) (774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601) := rfl
  have hBridge3 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt4 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge8 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge10 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge9.trans hBridge8
  have hInt11 : (774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8411849594867932236088056752251625564891541834582357154427780336422279343072006187890625 : Int) * (9576854178534742439025 : Int) * (4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249 : Int) = (80559056941816737162471924890386240790794826950472978489687272071124321334297622513606384363393775232431640625 : Int) * 774664217420976491347251957531566447423552873700085669987950425365264402448973596544211476911601601 * 5275679134255129541620849 := rfl
  have hBridge15 : (q11EdgeS001G010082F03LogP4 * (q11EdgeS001G010082F03LogY ^ 2)) = N3.frac (80559056941816737162471924890386240790794826950472978489687272071124321334297622513606384363393775232431640625) (4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (80559056941816737162471924890386240790794826950472978489687272071124321334297622513606384363393775232431640625 : Int) * 4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249 = (80559056941816737162471924890386240790794826950472978489687272071124321334297622513606384363393775232431640625 : Int) * 4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249 := rfl
  have hBridge19 : (q11EdgeS001G010082F03LogP4 * (q11EdgeS001G010082F03LogY ^ 2)) = q11EdgeS001G010082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 4 q11EdgeS001G010082F03LogP4 q11EdgeS001G010082F03LogP5 q11EdgeS001G010082F03LogP4_exact hBridge19
theorem q11EdgeS001G010082F03LogP6_exact : (q11EdgeS001G010082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F03LogP6 := by
  have hBridge1 : q11EdgeS001G010082F03LogP6 = N3.frac (771502341092055868799368058239025256965009206596194713656914404842701402604594503729198316986226175817198687913218913039394775390625) (21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401) := rfl
  have hBridge2 : q11EdgeS001G010082F03LogP5 = N3.frac (80559056941816737162471924890386240790794826950472978489687272071124321334297622513606384363393775232431640625) (4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249) := rfl
  have hBridge3 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hInt4 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge8 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge10 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge9.trans hBridge8
  have hInt11 : (4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (80559056941816737162471924890386240790794826950472978489687272071124321334297622513606384363393775232431640625 : Int) * (9576854178534742439025 : Int) * (21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401 : Int) = (771502341092055868799368058239025256965009206596194713656914404842701402604594503729198316986226175817198687913218913039394775390625 : Int) * 4086879847901924696005916141320749950219776027248966517740639297254477492073572200983275945829345997668959699267086083379249 * 5275679134255129541620849 := rfl
  have hBridge15 : (q11EdgeS001G010082F03LogP5 * (q11EdgeS001G010082F03LogY ^ 2)) = N3.frac (771502341092055868799368058239025256965009206596194713656914404842701402604594503729198316986226175817198687913218913039394775390625) (21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (771502341092055868799368058239025256965009206596194713656914404842701402604594503729198316986226175817198687913218913039394775390625 : Int) * 21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401 = (771502341092055868799368058239025256965009206596194713656914404842701402604594503729198316986226175817198687913218913039394775390625 : Int) * 21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401 := rfl
  have hBridge19 : (q11EdgeS001G010082F03LogP5 * (q11EdgeS001G010082F03LogY ^ 2)) = q11EdgeS001G010082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03LogY ^ 2) 5 q11EdgeS001G010082F03LogP5 q11EdgeS001G010082F03LogP6 q11EdgeS001G010082F03LogP5_exact hBridge19
def q11EdgeS001G010082F03LogPositive : QI := ⟨((488045697989 : Rat) / 137438953472), ((1952182791957 : Rat) / 549755813888)⟩
theorem q11EdgeS001G010082F03LogPositive_exact : logPos q11EdgeS001G010082F03LogArgument q11EdgeS001G010082F03LogK = q11EdgeS001G010082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082F03LogArgument q11EdgeS001G010082F03LogK q11EdgeS001G010082F03LogDown q11EdgeS001G010082F03LogUp q11EdgeS001G010082F03LogY q11EdgeS001G010082F03LogH0 q11EdgeS001G010082F03LogP6 q11EdgeS001G010082F03LogPositive
    q11EdgeS001G010082F03LogDown_exact q11EdgeS001G010082F03LogUp_exact q11EdgeS001G010082F03LogY_exact q11EdgeS001G010082F03LogH0_exact q11EdgeS001G010082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F03LogDown = N3.frac (1197373030681) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082F03LogUp = N3.frac (598686515341) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082F03LogY = N3.frac (97861402905) (2296884658457) := rfl
  have hBridge7 : q11EdgeS001G010082F03LogH0 = N3.frac (44982910429716245998610180417231724356492737494879618467531484227444571004898579880304308101134073323197595414419371264196164) (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739) := rfl
  have hBridge8 : q11EdgeS001G010082F03LogP6 = N3.frac (771502341092055868799368058239025256965009206596194713656914404842701402604594503729198316986226175817198687913218913039394775390625) (21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1197373030681 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1197373030680 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2296884658457 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2296884658456 rfl
  have hInt15 : (0 : Int) * 2296884658457 ≤ (97861402905 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 97861402905 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G010082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97861402905 : Int) * (44982910429716245998610180417231724356492737494879618467531484227444571004898579880304308101134073323197595414419371264196164 : Int) * (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 : Int) = (4402090721401988234494084935845454781998637636692814717323777238754605821665260654328786569092337036905252167777674537922280006159456420 : Int) * 2296884658457 * 44955678326921171656065077554528249452417536299738631695147032269799252412809294210816035404122805974358556691937946917171739 := rfl
  have hBridge21 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0) = N3.frac (4402090721401988234494084935845454781998637636692814717323777238754605821665260654328786569092337036905252167777674537922280006159456420) (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (4402090721401988234494084935845454781998637636692814717323777238754605821665260654328786569092337036905252167777674537922280006159456420 : Int) * (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 : Int) = (8804181442803976468988169871690909563997275273385629434647554477509211643330521308657573138184674073810504335555349075844560012318912840 : Int) * 1 * 103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) = N3.frac (8804181442803976468988169871690909563997275273385629434647554477509211643330521308657573138184674073810504335555349075844560012318912840) (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (49523283409983497769381079157509539147292088017713101728678971943129480525926967206215246970306953552339910371603278355548698576293187986440031663101259933475257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97861402905 : Int) * (771502341092055868799368058239025256965009206596194713656914404842701402604594503729198316986226175817198687913218913039394775390625 : Int) * (49523283409983497769381079157509539147292088017713101728678971943129480525926967206215246970306953552339910371603278355548698576293187986440031663101259933475257 : Int) = (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625 : Int) * 2296884658457 * 21561066737783961579412408054718291677616242200108978673507761611482901667533050823378629900719603172912591121317953534393973827080672654074632362401 := rfl
  have hBridge31 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) = N3.frac (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625) (49523283409983497769381079157509539147292088017713101728678971943129480525926967206215246970306953552339910371603278355548698576293187986440031663101259933475257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2296884658457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (97861402905 : Int) * (97861402905 : Int) * (5275679134255129541620849 : Int) = (9576854178534742439025 : Int) * 2296884658457 * 2296884658457 := rfl
  have hBridge36 : (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) = N3.frac (9576854178534742439025) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G010082F03LogY ^ 2) = (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogY) := pow_two q11EdgeS001G010082F03LogY
  have hBridge38 : (q11EdgeS001G010082F03LogY ^ 2) = N3.frac (9576854178534742439025) (5275679134255129541620849) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5275679134255129541620849 - (9576854178534742439025 : Int) * 1) * (5275679134255129541620849 : Int) = (5266102280076594799181824 : Int) * 1 * 5275679134255129541620849 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2)) = N3.frac (5266102280076594799181824) (5275679134255129541620849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (49523283409983497769381079157509539147292088017713101728678971943129480525926967206215246970306953552339910371603278355548698576293187986440031663101259933475257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5275679134255129541620849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49433384602343706818573506594550084286715079678506348821803466558636235620246876772122609347441879046605698379756808337598071419077892140534133360664535663378432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5266102280076594799181824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625 : Int) * 5275679134255129541620849 * (49433384602343706818573506594550084286715079678506348821803466558636235620246876772122609347441879046605698379756808337598071419077892140534133360664535663378432 : Int) = (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625 : Int) * 49523283409983497769381079157509539147292088017713101728678971943129480525926967206215246970306953552339910371603278355548698576293187986440031663101259933475257 * (5266102280076594799181824 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))) = N3.frac (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625) (49433384602343706818573506594550084286715079678506348821803466558636235620246876772122609347441879046605698379756808337598071419077892140534133360664535663378432) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (49433384602343706818573506594550084286715079678506348821803466558636235620246876772122609347441879046605698379756808337598071419077892140534133360664535663378432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625 : Int) * (24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216 : Int) = (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625 : Int) * 1 * 49433384602343706818573506594550084286715079678506348821803466558636235620246876772122609347441879046605698379756808337598071419077892140534133360664535663378432 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2)))) = N3.frac (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625) (24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS001G010082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G010082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G010082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G010082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((598686515341 : Int) * 1099511627776 - (1197373030681 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G010082F03LogUp - q11EdgeS001G010082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1197373030681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1197373030681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1197373030681 : Int) = (1 : Int) * 1099511627776 * (1197373030681 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G010082F03LogUp - q11EdgeS001G010082F03LogDown) / q11EdgeS001G010082F03LogDown) = N3.frac (1) (1197373030681) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((8804181442803976468988169871690909563997275273385629434647554477509211643330521308657573138184674073810504335555349075844560012318912840 : Int) * 24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216 - (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625 : Int) * 103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723) * (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) = (23181859985079031462485115476154449781426053895063471551291582281698885313544093418940376557284689371453780418022776480337238341866743338241247795885845851688205 : Int) * 103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 * 24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) = N3.frac (23181859985079031462485115476154449781426053895063471551291582281698885313544093418940376557284689371453780418022776480337238341866743338241247795885845851688205) (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G010082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((23181859985079031462485115476154449781426053895063471551291582281698885313544093418940376557284689371453780418022776480337238341866743338241247795885845851688205 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376) * (25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 : Int) = (92073313422961497850662001536708149977861019601127230945074913977411534645755438017183096481699789231838697965523911332735709200367789339333596273407759105614916280817771453821 : Int) * 271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) + ((q11EdgeS001G010082F03LogK : Rat) * L2.lo)) = N3.frac (92073313422961497850662001536708149977861019601127230945074913977411534645755438017183096481699789231838697965523911332735709200367789339333596273407759105614916280817771453821) (25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((8804181442803976468988169871690909563997275273385629434647554477509211643330521308657573138184674073810504335555349075844560012318912840 : Int) * 24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216 + (75500301443760417071344776156716755466323923453744594513010406511409885108896839133591601511236985127104248426312869724414370251853931884765625 : Int) * 103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723) * (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) = (23181859985079033123491747238883625351011129342832091810417898264079964599773036669957848953015150310469013665236449276630703720749877275357393336672347316531955 : Int) * 103258007859633092547603304731397835037274150136782566639476306159415013354149408905285416834457431170099032587017362970285805801427746723 * 24716692301171853409286753297275042143357539839253174410901733279318117810123438386061304673720939523302849189878404168799035709538946070267066680332267831689216 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) = N3.frac (23181859985079033123491747238883625351011129342832091810417898264079964599773036669957848953015150310469013665236449276630703720749877275357393336672347316531955) (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1197373030681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((23181859985079033123491747238883625351011129342832091810417898264079964599773036669957848953015150310469013665236449276630703720749877275357393336672347316531955 : Int) * 1197373030681 + (1 : Int) * 271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376) * (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) = (23181859985306099884097051605501889679716601734947443063319619889874264174824080942519756141313867508216071591779679411948452378998345220670744628720862476088051 : Int) * 271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 * 1197373030681 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) + ((q11EdgeS001G010082F03LogUp - q11EdgeS001G010082F03LogDown) / q11EdgeS001G010082F03LogDown)) = N3.frac (23181859985306099884097051605501889679716601734947443063319619889874264174824080942519756141313867508216071591779679411948452378998345220670744628720862476088051) (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G010082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((23181859985306099884097051605501889679716601734947443063319619889874264174824080942519756141313867508216071591779679411948452378998345220670744628720862476088051 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376) * (25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 : Int) = (92073313422983152782967466682383035902753570953745839308218138912879665086837398967456789191010889929164944506624561605619398197882029042675408769293575551753730698410609238659 : Int) * 271883615312890387502154286270025463576932938231784918519919066072499295911357822246674351410930334756331341088662445856789392804928406772937733483654946148581376 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) + ((q11EdgeS001G010082F03LogUp - q11EdgeS001G010082F03LogDown) / q11EdgeS001G010082F03LogDown)) + ((q11EdgeS001G010082F03LogK : Rat) * L2.hi)) = N3.frac (92073313422983152782967466682383035902753570953745839308218138912879665086837398967456789191010889929164944506624561605619398197882029042675408769293575551753730698410609238659) (25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3904365583912 : Int) * 25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 ≤ (92073313422961497850662001536708149977861019601127230945074913977411534645755438017183096481699789231838697965523911332735709200367789339333596273407759105614916280817771453821 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15910929748858867071580268884431151183737440366728577486724844712298524241343937565172065624721813329778636727214676776162082272089273827430548004463186096711815619473724932096 rfl
  have hInt114 : (92073313422961497850662001536708149977861019601127230945074913977411534645755438017183096481699789231838697965523911332735709200367789339333596273407759105614916280817771453821 : Int) * 1099511627776 < ((3904365583912 : Int)+1) * 25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10017912348699191428915096856347339223913787415691096291801372373778145061725923107461520439705594388529939960470569296300895404772337231084784549748902120888184380526275067903 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) + ((q11EdgeS001G010082F03LogK : Rat) * L2.lo))) = N3.frac (3904365583912) 1099511627776 := root129_rdn_cert (3904365583912 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3904365583914 : Int)-1) * 25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 < (92073313422983152782967466682383035902753570953745839308218138912879665086837398967456789191010889929164944506624561605619398197882029042675408769293575551753730698410609238659 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13791937519861879352911692505373076391442854051763076330875285471745602003769740417610398863724430945335728229972913880322418555631267042506559175090368221390300025821157392383 rfl
  have hInt118 : (92073313422983152782967466682383035902753570953745839308218138912879665086837398967456789191010889929164944506624561605619398197882029042675408769293575551753730698410609238659 : Int) * 1099511627776 ≤ (3904365583914 : Int) * 25928842097558058500495365740778490407651227782419673778526217086076669303069860672633586064427407718308576687685246072462977676861611058515332554212088217600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12136904577696179147583673235405414016208373730656597447650931614331067299300120255023187200702976772972848457712332192140559121230344016008773379121719996209699974178842607616 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) + ((q11EdgeS001G010082F03LogUp - q11EdgeS001G010082F03LogDown) / q11EdgeS001G010082F03LogDown)) + ((q11EdgeS001G010082F03LogK : Rat) * L2.hi))) = N3.frac (3904365583914) 1099511627776 := root129_rup_cert (3904365583914 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G010082F03LogPositive.lo = N3.frac (488045697989) (137438953472) := rfl
  have hBridge121 : q11EdgeS001G010082F03LogPositive.hi = N3.frac (1952182791957) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3904365583912 : Int) * 137438953472 = (488045697989 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) - ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) + ((q11EdgeS001G010082F03LogK : Rat) * L2.lo))) = q11EdgeS001G010082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3904365583914 : Int) * 549755813888 = (1952182791957 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogH0)) + ((2 : Rat) * ((q11EdgeS001G010082F03LogY * q11EdgeS001G010082F03LogP6) / ((1 : Rat) - (q11EdgeS001G010082F03LogY ^ 2))))) + ((q11EdgeS001G010082F03LogUp - q11EdgeS001G010082F03LogDown) / q11EdgeS001G010082F03LogDown)) + ((q11EdgeS001G010082F03LogK : Rat) * L2.hi))) = q11EdgeS001G010082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G010082F03LogValue : QI := ⟨((488045697989 : Rat) / 137438953472), ((1952182791957 : Rat) / 549755813888)⟩
theorem q11EdgeS001G010082F03LogValue_exact : logI q11EdgeS001G010082F03LogArgument = q11EdgeS001G010082F03LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082F03LogArgument q11EdgeS001G010082F03LogK q11EdgeS001G010082F03LogPositive q11EdgeS001G010082F03LogValue q11EdgeS001G010082F03LogK_exact q11EdgeS001G010082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F03LogArgument = N3.frac (3413367825915827290217689051797486787836601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (3413367825915827290217689051797486787836601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3413367825915827290217689051797486787836600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F03LogPositive.lo = N3.frac (488045697989) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G010082F03LogPositive.hi = N3.frac (1952182791957) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G010082F03LogValue.lo = N3.frac (488045697989) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G010082F03LogValue.hi = N3.frac (1952182791957) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (488045697989 : Int) * 137438953472 = (488045697989 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G010082F03LogPositive.lo = q11EdgeS001G010082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1952182791957 : Int) * 549755813888 = (1952182791957 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G010082F03LogPositive.hi = q11EdgeS001G010082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082F03AtanMagnitude : Rat := ((1847322048783153932949 : Rat) / 27732183387500000000)
def q11EdgeS001G010082F03AtanReduced : Rat := ((27732183387500000000 : Rat) / 1847322048783153932949)
def q11EdgeS001G010082F03AtanRatio : Rat := ((27732183387500000000 : Rat) / 1847322048783153932949)
def q11EdgeS001G010082F03AtanDown : Rat := ((8252989271 : Rat) / 549755813888)
def q11EdgeS001G010082F03AtanUp : Rat := ((16505978543 : Rat) / 1099511627776)
def q11EdgeS001G010082F03AtanIndex : Nat := 0
theorem q11EdgeS001G010082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082F03AtanArgument = q11EdgeS001G010082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082F03AtanArgument = N3.frac (1847322048783153932949) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (1847322048783153932949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847322048783153932949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082F03AtanMagnitude = N3.frac (1847322048783153932949) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1847322048783153932949 : Int) * 27732183387500000000 = (1847322048783153932949 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082F03AtanArgument = q11EdgeS001G010082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082F03AtanMagnitude = q11EdgeS001G010082F03AtanReduced := by
  have hBridge1 : q11EdgeS001G010082F03AtanMagnitude = N3.frac (1847322048783153932949) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (1847322048783153932949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1819589865395653932948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (1847322048783153932949 : Int) = (27732183387500000000 : Int) * 1 * (1847322048783153932949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082F03AtanMagnitude) = N3.frac (27732183387500000000) (1847322048783153932949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082F03AtanReduced = N3.frac (27732183387500000000) (1847322048783153932949) := rfl
  have hInt14 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 1847322048783153932949 = (27732183387500000000 : Int) * 1847322048783153932949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082F03AtanMagnitude) = q11EdgeS001G010082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082F03AtanIndex_exact : atIdx q11EdgeS001G010082F03AtanReduced = q11EdgeS001G010082F03AtanIndex := by
  have hBridge1 : q11EdgeS001G010082F03AtanReduced = N3.frac (27732183387500000000) (1847322048783153932949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1847322048783153932949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1847322048783153932948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 1847322048783153932949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1625464581683153932948 rfl
  have hBridge13 : q11EdgeS001G010082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082F03AtanIndex]
theorem q11EdgeS001G010082F03AtanRatio_exact : (q11EdgeS001G010082F03AtanReduced - (q11EdgeS001G010082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082F03AtanReduced * ((q11EdgeS001G010082F03AtanIndex : Rat) / 4)) = q11EdgeS001G010082F03AtanRatio := by
  have hBridge1 : q11EdgeS001G010082F03AtanReduced = N3.frac (27732183387500000000) (1847322048783153932949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 1847322048783153932949) * (1847322048783153932949 : Int) = (27732183387500000000 : Int) * 1847322048783153932949 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082F03AtanReduced - ((q11EdgeS001G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (1847322048783153932949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1847322048783153932949 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082F03AtanReduced * ((q11EdgeS001G010082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082F03AtanReduced * ((q11EdgeS001G010082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (1847322048783153932949 : Int) = (27732183387500000000 : Int) * 1847322048783153932949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F03AtanReduced - ((q11EdgeS001G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F03AtanReduced * ((q11EdgeS001G010082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (1847322048783153932949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082F03AtanRatio = N3.frac (27732183387500000000) (1847322048783153932949) := rfl
  have hInt35 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1847322048783153932949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 1847322048783153932949 = (27732183387500000000 : Int) * 1847322048783153932949 := rfl
  have hBridge38 : ((q11EdgeS001G010082F03AtanReduced - ((q11EdgeS001G010082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082F03AtanReduced * ((q11EdgeS001G010082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082F03AtanDown_exact : rdn q11EdgeS001G010082F03AtanRatio = q11EdgeS001G010082F03AtanDown := by
  have hBridge1 : q11EdgeS001G010082F03AtanRatio = N3.frac (27732183387500000000) (1847322048783153932949) := rfl
  have hInt2 : 0 < (1847322048783153932949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16505978542 : Int) * 1847322048783153932949 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794454742860899219642 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((16505978542 : Int)+1) * 1847322048783153932949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1052867305922254713306 rfl
  have hBridge5 : (rdn q11EdgeS001G010082F03AtanRatio) = N3.frac (16505978542) 1099511627776 := root129_rdn_cert (16505978542 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16505978542 : Int) * 549755813888 = (8252989271 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082F03AtanRatio) = q11EdgeS001G010082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082F03AtanUp_exact : rup q11EdgeS001G010082F03AtanRatio = q11EdgeS001G010082F03AtanUp := by
  have hBridge1 : q11EdgeS001G010082F03AtanRatio = N3.frac (27732183387500000000) (1847322048783153932949) := rfl
  have hInt2 : 0 < (1847322048783153932949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16505978543 : Int)-1) * 1847322048783153932949 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794454742860899219641 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (16505978543 : Int) * 1847322048783153932949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1052867305922254713307 rfl
  have hBridge5 : (rup q11EdgeS001G010082F03AtanRatio) = N3.frac (16505978543) 1099511627776 := root129_rup_cert (16505978543 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082F03AtanUp = N3.frac (16505978543) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16505978543 : Int) * 1099511627776 = (16505978543 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082F03AtanRatio) = q11EdgeS001G010082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082F03AtanH0 : Rat := ((8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G010082F03AtanH1 : Rat := ((9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G010082F03AtanH2 : Rat := ((19128561722447250331979655977074025107873487744791134056271782875340036917 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G010082F03AtanH3 : Rat := ((9041456586825807619531746380029942498465087715359 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G010082F03AtanH4 : Rat := ((3323932997453065060439015 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G010082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082F03AtanP1 : Rat := ((68111831907241111441 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G010082F03AtanP2 : Rat := ((4639221645760268340529551230700981096481 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G010082F03AtanP3 : Rat := ((315985884916457865845490278631781961023816058211553293939121 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G010082F03AtanP4 : Rat := ((21522377478490612708363857612820317721561385437612903127267898940883705030583361 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G010082F03AtanP5 : Rat := ((1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G010082F03AtanP6 : Rat := ((99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G010082F03AtanH6_exact : hsum (-q11EdgeS001G010082F03AtanDown ^ 2) 6 0 = q11EdgeS001G010082F03AtanH6 := by
  have hBridge1 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge8 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (-68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082F03AtanH5_exact : hsum (-q11EdgeS001G010082F03AtanDown ^ 2) 5 1 = q11EdgeS001G010082F03AtanH5 := by
  have hBridge1 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge8 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (-68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-68111831907241111441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH6)) = q11EdgeS001G010082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F03AtanDown ^ 2) 5 0 q11EdgeS001G010082F03AtanH6 q11EdgeS001G010082F03AtanH5 q11EdgeS001G010082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d7711a3d2eba258f : q11EdgeS001G010082F03AtanH4 = N3.frac (3323932997453065060439015) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanH4_exact : hsum (-q11EdgeS001G010082F03AtanDown ^ 2) 4 2 = q11EdgeS001G010082F03AtanH4 := by
  have hBridge1 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge8 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (-68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F03AtanH4 = N3.frac (3323932997453065060439015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d7711a3d2eba258f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-68111831907241111441 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-68111831907241111441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH5) = N3.frac (-68111831907241111441) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-68111831907241111441 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323932997453065060439015 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH5)) = N3.frac (3323932997453065060439015) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323932997453065060439015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323932997453065060439015 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH5)) = q11EdgeS001G010082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F03AtanDown ^ 2) 4 1 q11EdgeS001G010082F03AtanH5 q11EdgeS001G010082F03AtanH4 q11EdgeS001G010082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8e824f1a5e98e873 : q11EdgeS001G010082F03AtanH3 = N3.frac (9041456586825807619531746380029942498465087715359) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanH3_exact : hsum (-q11EdgeS001G010082F03AtanDown ^ 2) 3 3 = q11EdgeS001G010082F03AtanH3 := by
  have hBridge1 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge8 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (-68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F03AtanH3 = N3.frac (9041456586825807619531746380029942498465087715359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8e824f1a5e98e873
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F03AtanH4 = N3.frac (3323932997453065060439015) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d7711a3d2eba258f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-68111831907241111441 : Int) * (3323932997453065060439015 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-226399165593455264793360343151240807999270615 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH4) = N3.frac (-226399165593455264793360343151240807999270615) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-226399165593455264793360343151240807999270615 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041456586825807619531746380029942498465087715359 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH4)) = N3.frac (9041456586825807619531746380029942498465087715359) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041456586825807619531746380029942498465087715359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041456586825807619531746380029942498465087715359 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH4)) = q11EdgeS001G010082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F03AtanDown ^ 2) 3 2 q11EdgeS001G010082F03AtanH4 q11EdgeS001G010082F03AtanH3 q11EdgeS001G010082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1a3743e0d6d60db4 : q11EdgeS001G010082F03AtanH2 = N3.frac (19128561722447250331979655977074025107873487744791134056271782875340036917) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanH2_exact : hsum (-q11EdgeS001G010082F03AtanDown ^ 2) 2 4 = q11EdgeS001G010082F03AtanH2 := by
  have hBridge1 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge8 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (-68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F03AtanH2 = N3.frac (19128561722447250331979655977074025107873487744791134056271782875340036917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a3743e0d6d60db4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F03AtanH3 = N3.frac (9041456586825807619531746380029942498465087715359) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8e824f1a5e98e873
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-68111831907241111441 : Int) * (9041456586825807619531746380029942498465087715359 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-615830171238497357897454631577889264197265213035494927746854606322319 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH3) = N3.frac (-615830171238497357897454631577889264197265213035494927746854606322319) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-615830171238497357897454631577889264197265213035494927746854606322319 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19128561722447250331979655977074025107873487744791134056271782875340036917 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH3)) = N3.frac (19128561722447250331979655977074025107873487744791134056271782875340036917) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19128561722447250331979655977074025107873487744791134056271782875340036917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19128561722447250331979655977074025107873487744791134056271782875340036917 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH3)) = q11EdgeS001G010082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F03AtanDown ^ 2) 2 3 q11EdgeS001G010082F03AtanH3 q11EdgeS001G010082F03AtanH2 q11EdgeS001G010082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_985b322465ae3ecc : q11EdgeS001G010082F03AtanH1 = N3.frac (9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanH1_exact : hsum (-q11EdgeS001G010082F03AtanDown ^ 2) 1 5 = q11EdgeS001G010082F03AtanH1 := by
  have hBridge1 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge8 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (-68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F03AtanH1 = N3.frac (9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_985b322465ae3ecc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F03AtanH2 = N3.frac (19128561722447250331979655977074025107873487744791134056271782875340036917) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_1a3743e0d6d60db4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68111831907241111441 : Int) * (19128561722447250331979655977074025107873487744791134056271782875340036917 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1302881380666613618367304973028185187078693120652467794740529184888693594614590870385051067397 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH2) = N3.frac (-1302881380666613618367304973028185187078693120652467794740529184888693594614590870385051067397) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1302881380666613618367304973028185187078693120652467794740529184888693594614590870385051067397 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH2)) = N3.frac (9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH2)) = q11EdgeS001G010082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F03AtanDown ^ 2) 1 4 q11EdgeS001G010082F03AtanH2 q11EdgeS001G010082F03AtanH1 q11EdgeS001G010082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b9f4e29464311d3 : q11EdgeS001G010082F03AtanH0 = N3.frac (8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanH0_exact : hsum (-q11EdgeS001G010082F03AtanDown ^ 2) 0 6 = q11EdgeS001G010082F03AtanH0 := by
  have hBridge1 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge8 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (-68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082F03AtanH0 = N3.frac (8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b9f4e29464311d3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082F03AtanH1 = N3.frac (9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_985b322465ae3ecc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68111831907241111441 : Int) * (9635669878340626922187297033409130769368092101105652021614763599856766709829759765678525927103483 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-656303127067203191262386947556294452181801374462162398689777810475162402214873854161095347988200341219271862742249003 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH1) = N3.frac (-656303127067203191262386947556294452181801374462162398689777810475162402214873854161095347988200341219271862742249003) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-656303127067203191262386947556294452181801374462162398689777810475162402214873854161095347988200341219271862742249003 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH1)) = N3.frac (8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082F03AtanDown ^ 2)) * q11EdgeS001G010082F03AtanH1)) = q11EdgeS001G010082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082F03AtanDown ^ 2) 0 5 q11EdgeS001G010082F03AtanH1 q11EdgeS001G010082F03AtanH0 q11EdgeS001G010082F03AtanH1_exact hBridge33
theorem q11EdgeS001G010082F03AtanP0_exact : (q11EdgeS001G010082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082F03AtanP0 := by
  have hBridge1 : q11EdgeS001G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2cfb5f68a441e6ed : q11EdgeS001G010082F03AtanP1 = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanP1_exact : (q11EdgeS001G010082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082F03AtanP1 := by
  have hBridge1 : q11EdgeS001G010082F03AtanP1 = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2cfb5f68a441e6ed
  have hBridge2 : q11EdgeS001G010082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge10 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (68111831907241111441 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F03AtanP0 * (q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68111831907241111441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (68111831907241111441 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F03AtanP0 * (q11EdgeS001G010082F03AtanDown ^ 2)) = q11EdgeS001G010082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03AtanDown ^ 2) 0 q11EdgeS001G010082F03AtanP0 q11EdgeS001G010082F03AtanP1 q11EdgeS001G010082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba0e99d29356ca72 : q11EdgeS001G010082F03AtanP2 = N3.frac (4639221645760268340529551230700981096481) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanP2_exact : (q11EdgeS001G010082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082F03AtanP2 := by
  have hBridge1 : q11EdgeS001G010082F03AtanP2 = N3.frac (4639221645760268340529551230700981096481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba0e99d29356ca72
  have hBridge2 : q11EdgeS001G010082F03AtanP1 = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2cfb5f68a441e6ed
  have hBridge3 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge10 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68111831907241111441 : Int) * (68111831907241111441 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4639221645760268340529551230700981096481 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F03AtanP1 * (q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (4639221645760268340529551230700981096481) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4639221645760268340529551230700981096481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4639221645760268340529551230700981096481 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F03AtanP1 * (q11EdgeS001G010082F03AtanDown ^ 2)) = q11EdgeS001G010082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03AtanDown ^ 2) 1 q11EdgeS001G010082F03AtanP1 q11EdgeS001G010082F03AtanP2 q11EdgeS001G010082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c3f296b2564665b8 : q11EdgeS001G010082F03AtanP3 = N3.frac (315985884916457865845490278631781961023816058211553293939121) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanP3_exact : (q11EdgeS001G010082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082F03AtanP3 := by
  have hBridge1 : q11EdgeS001G010082F03AtanP3 = N3.frac (315985884916457865845490278631781961023816058211553293939121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c3f296b2564665b8
  have hBridge2 : q11EdgeS001G010082F03AtanP2 = N3.frac (4639221645760268340529551230700981096481) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ba0e99d29356ca72
  have hBridge3 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge10 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4639221645760268340529551230700981096481 : Int) * (68111831907241111441 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (315985884916457865845490278631781961023816058211553293939121 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F03AtanP2 * (q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (315985884916457865845490278631781961023816058211553293939121) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (315985884916457865845490278631781961023816058211553293939121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (315985884916457865845490278631781961023816058211553293939121 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F03AtanP2 * (q11EdgeS001G010082F03AtanDown ^ 2)) = q11EdgeS001G010082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03AtanDown ^ 2) 2 q11EdgeS001G010082F03AtanP2 q11EdgeS001G010082F03AtanP3 q11EdgeS001G010082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9006d988c7662f25 : q11EdgeS001G010082F03AtanP4 = N3.frac (21522377478490612708363857612820317721561385437612903127267898940883705030583361) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanP4_exact : (q11EdgeS001G010082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082F03AtanP4 := by
  have hBridge1 : q11EdgeS001G010082F03AtanP4 = N3.frac (21522377478490612708363857612820317721561385437612903127267898940883705030583361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9006d988c7662f25
  have hBridge2 : q11EdgeS001G010082F03AtanP3 = N3.frac (315985884916457865845490278631781961023816058211553293939121) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c3f296b2564665b8
  have hBridge3 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge10 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (315985884916457865845490278631781961023816058211553293939121 : Int) * (68111831907241111441 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (21522377478490612708363857612820317721561385437612903127267898940883705030583361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F03AtanP3 * (q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (21522377478490612708363857612820317721561385437612903127267898940883705030583361) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21522377478490612708363857612820317721561385437612903127267898940883705030583361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (21522377478490612708363857612820317721561385437612903127267898940883705030583361 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F03AtanP3 * (q11EdgeS001G010082F03AtanDown ^ 2)) = q11EdgeS001G010082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03AtanDown ^ 2) 3 q11EdgeS001G010082F03AtanP3 q11EdgeS001G010082F03AtanP4 q11EdgeS001G010082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_02ab1299edac5ed8 : q11EdgeS001G010082F03AtanP5 = N3.frac (1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanP5_exact : (q11EdgeS001G010082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082F03AtanP5 := by
  have hBridge1 : q11EdgeS001G010082F03AtanP5 = N3.frac (1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02ab1299edac5ed8
  have hBridge2 : q11EdgeS001G010082F03AtanP4 = N3.frac (21522377478490612708363857612820317721561385437612903127267898940883705030583361) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_9006d988c7662f25
  have hBridge3 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge10 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21522377478490612708363857612820317721561385437612903127267898940883705030583361 : Int) * (68111831907241111441 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F03AtanP4 * (q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F03AtanP4 * (q11EdgeS001G010082F03AtanDown ^ 2)) = q11EdgeS001G010082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03AtanDown ^ 2) 4 q11EdgeS001G010082F03AtanP4 q11EdgeS001G010082F03AtanP5 q11EdgeS001G010082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f384730952cb41e4 : q11EdgeS001G010082F03AtanP6 = N3.frac (99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanP6_exact : (q11EdgeS001G010082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082F03AtanP6 := by
  have hBridge1 : q11EdgeS001G010082F03AtanP6 = N3.frac (99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f384730952cb41e4
  have hBridge2 : q11EdgeS001G010082F03AtanP5 = N3.frac (1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_02ab1299edac5ed8
  have hBridge3 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8252989271 : Int) * (8252989271 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68111831907241111441 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082F03AtanDown ^ 2) = (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanDown) := pow_two q11EdgeS001G010082F03AtanDown
  have hBridge10 : (q11EdgeS001G010082F03AtanDown ^ 2) = N3.frac (68111831907241111441) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1465928557059144412317101900853586291306668241388651195551565023491743216585143022516442330241333201 : Int) * (68111831907241111441 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082F03AtanP5 * (q11EdgeS001G010082F03AtanDown ^ 2)) = N3.frac (99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082F03AtanP5 * (q11EdgeS001G010082F03AtanDown ^ 2)) = q11EdgeS001G010082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082F03AtanDown ^ 2) 5 q11EdgeS001G010082F03AtanP5 q11EdgeS001G010082F03AtanP6 q11EdgeS001G010082F03AtanP5_exact hBridge19
def q11EdgeS001G010082F03AtanSeries : QI := ⟨((283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Rat) / (45045 * 2 ^ 507)), ((283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G010082F03AtanShifted : QI := ⟨((283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Rat) / (45045 * 2 ^ 507)), ((283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G010082F03AtanPositive : QI := ⟨((560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221 : Rat) / (859165191650390625 * 2 ^ 507)), ((560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G010082F03AtanValue : QI := ⟨((855302043707 : Rat) / 549755813888), ((213825510927 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_516e35ffe7ebf502 : q11EdgeS001G010082F03AtanSeries.lo = N3.frac (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cec69cc506839a25 : q11EdgeS001G010082F03AtanSeries.hi = N3.frac (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanSeries_exact : atser q11EdgeS001G010082F03AtanRatio = q11EdgeS001G010082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082F03AtanRatio q11EdgeS001G010082F03AtanDown q11EdgeS001G010082F03AtanUp q11EdgeS001G010082F03AtanH0 q11EdgeS001G010082F03AtanP6 q11EdgeS001G010082F03AtanSeries
    q11EdgeS001G010082F03AtanDown_exact q11EdgeS001G010082F03AtanUp_exact q11EdgeS001G010082F03AtanH0_exact q11EdgeS001G010082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F03AtanDown = N3.frac (8252989271) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G010082F03AtanUp = N3.frac (16505978543) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082F03AtanH0 = N3.frac (8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4b9f4e29464311d3
  have hBridge7 : q11EdgeS001G010082F03AtanP6 = N3.frac (99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f384730952cb41e4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (8252989271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8252989271 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8252989271 : Int) * (8737132590985372506923737545660291502962301179243955290685523767515056097645006551333066589335290692164058551267697267157 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (72107461532706710617579979179554258384680336349771010905631313888317256304827367434876509309312717104096138995428108994722741672547 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanH0) = N3.frac (72107461532706710617579979179554258384680336349771010905631313888317256304827367434876509309312717104096138995428108994722741672547) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8252989271 : Int) * (99847079466436954615776326083810523879857969966393907041452936561655930803074049161746655074407104586528130032854252641 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (824036875577188591041915946505485700377357119136489145372882437694790026911288541550421687949219540838791548300839024552896414711 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanP6) = N3.frac (824036875577188591041915946505485700377357119136489145372882437694790026911288541550421687949219540838791548300839024552896414711) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (824036875577188591041915946505485700377357119136489145372882437694790026911288541550421687949219540838791548300839024552896414711 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (824036875577188591041915946505485700377357119136489145372882437694790026911288541550421687949219540838791548300839024552896414711 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanP6) / (13 : Rat)) = N3.frac (824036875577188591041915946505485700377357119136489145372882437694790026911288541550421687949219540838791548300839024552896414711) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((72107461532706710617579979179554258384680336349771010905631313888317256304827367434876509309312717104096138995428108994722741672547 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (824036875577188591041915946505485700377357119136489145372882437694790026911288541550421687949219540838791548300839024552896414711 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanH0) - ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanP6) / (13 : Rat))) = N3.frac (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((72107461532706710617579979179554258384680336349771010905631313888317256304827367434876509309312717104096138995428108994722741672547 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (824036875577188591041915946505485700377357119136489145372882437694790026911288541550421687949219540838791548300839024552896414711 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (283310859109712866224518729133619955861766231844835969827710024423157296521134670413748812788548611271448858646000849325841923406437636182625696492051261999 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanH0) + ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanP6) / (13 : Rat))) = N3.frac (283310859109712866224518729133619955861766231844835969827710024423157296521134670413748812788548611271448858646000849325841923406437636182625696492051261999) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16505978543 : Int) * 549755813888 - (8252989271 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G010082F03AtanUp - q11EdgeS001G010082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((283310859109712866224518729133619955861766231844835969827710024423157296521134670413748812788548611271448858646000849325841923406437636182625696492051261999 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanH0) + ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F03AtanUp - q11EdgeS001G010082F03AtanDown)) = N3.frac (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082F03AtanSeries.lo = N3.frac (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_516e35ffe7ebf502
  have hBridge52 : q11EdgeS001G010082F03AtanSeries.hi = N3.frac (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cec69cc506839a25
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanH0) - ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanP6) / (13 : Rat))) = q11EdgeS001G010082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanH0) + ((q11EdgeS001G010082F03AtanDown * q11EdgeS001G010082F03AtanP6) / (13 : Rat))) + (q11EdgeS001G010082F03AtanUp - q11EdgeS001G010082F03AtanDown)) = q11EdgeS001G010082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_341416bf4f2e2059 : q11EdgeS001G010082F03AtanShifted.lo = N3.frac (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_43e30ba8516a919d : q11EdgeS001G010082F03AtanShifted.hi = N3.frac (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanShifted_exact : atanS q11EdgeS001G010082F03AtanReduced = q11EdgeS001G010082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082F03AtanReduced q11EdgeS001G010082F03AtanRatio q11EdgeS001G010082F03AtanIndex q11EdgeS001G010082F03AtanSeries q11EdgeS001G010082F03AtanShifted
    q11EdgeS001G010082F03AtanIndex_exact q11EdgeS001G010082F03AtanRatio_exact q11EdgeS001G010082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F03AtanSeries.lo = N3.frac (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_516e35ffe7ebf502
  have hBridge5 : q11EdgeS001G010082F03AtanSeries.hi = N3.frac (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cec69cc506839a25
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082F03AtanSeries.lo) = N3.frac (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082F03AtanSeries.hi) = N3.frac (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082F03AtanShifted.lo = N3.frac (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_341416bf4f2e2059
  have hBridge17 : q11EdgeS001G010082F03AtanShifted.hi = N3.frac (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43e30ba8516a919d
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082F03AtanSeries.lo) = q11EdgeS001G010082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082F03AtanSeries.hi) = q11EdgeS001G010082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_264a00b6e9ceaddd : q11EdgeS001G010082F03AtanPositive.lo = N3.frac (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_835cc913578eea59 : q11EdgeS001G010082F03AtanPositive.hi = N3.frac (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G010082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082F03AtanPositive_exact : atanP q11EdgeS001G010082F03AtanMagnitude = q11EdgeS001G010082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082F03AtanMagnitude q11EdgeS001G010082F03AtanReduced q11EdgeS001G010082F03AtanShifted q11EdgeS001G010082F03AtanPositive
    q11EdgeS001G010082F03AtanReduced_exact q11EdgeS001G010082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F03AtanMagnitude = N3.frac (1847322048783153932949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (1847322048783153932949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1819589865395653932948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082F03AtanShifted.lo = N3.frac (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_341416bf4f2e2059
  have hBridge24 : q11EdgeS001G010082F03AtanShifted.hi = N3.frac (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_43e30ba8516a919d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (283310859126878291450224767959618985062942156679118880391228533394159582317805186768135573330335621575708501692985029515339452865461739461980376766907443759 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F03AtanShifted.hi) = N3.frac (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (283310859109712866224513018558072205944830311367326686811806409338321680651357236338455587893662116041855914223703361234423910581007911368185544919897314769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F03AtanShifted.lo) = N3.frac (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082F03AtanPositive.lo = N3.frac (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_264a00b6e9ceaddd
  have hBridge46 : q11EdgeS001G010082F03AtanPositive.hi = N3.frac (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_835cc913578eea59
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082F03AtanShifted.hi) = q11EdgeS001G010082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082F03AtanShifted.lo) = q11EdgeS001G010082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082F03AtanValue_exact : atanI q11EdgeS001G010082F03AtanArgument = q11EdgeS001G010082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082F03AtanArgument q11EdgeS001G010082F03AtanMagnitude q11EdgeS001G010082F03AtanPositive q11EdgeS001G010082F03AtanValue
    q11EdgeS001G010082F03AtanMagnitude_exact q11EdgeS001G010082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F03AtanArgument = N3.frac (1847322048783153932949) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (1847322048783153932949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847322048783153932949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082F03AtanPositive.lo = N3.frac (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_264a00b6e9ceaddd
  have hBridge10 : q11EdgeS001G010082F03AtanPositive.hi = N3.frac (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_835cc913578eea59
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1710604087414 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 218612559003072167791521389415066544119744445091320915562757609282573621181904384384859206455896731998653542422211895498852988543449677523212117835213905742201263275114496 rfl
  have hInt13 : (560059481683779864862731458200609036251196514990878050111868531126914794445774324962060547632704166189713246070561731936068610056362063267881630923571008391278470940726221 : Int) * 1099511627776 < ((1710604087414 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 141372499426326539568693771457978387060916299449718765692796247348018045954444652052437915880090457354036132105439333501660173861602586954539795068261294257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G010082F03AtanPositive.lo) = N3.frac (1710604087414) 1099511627776 := root129_rdn_cert (1710604087414 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1710604087416 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 218612560982230715084565751265788756697816611865174861194402654071439557162279629387812706847518231496763170626441378846036204685783428698132377059542847210190240871350271 rfl
  have hInt17 : (560059481684107269367890448537188608430234526321362358049850046139137164743578277381765934889831252587679085538696167476202792496620669832764011490979000750616388220087347 : Int) * 1099511627776 ≤ (1710604087416 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 141372497447167992275649409607256174482844132675864820061151202559152109974069407049484415488468957855926503901209850154476957719268835779619535843932352789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G010082F03AtanPositive.hi) = N3.frac (1710604087416) 1099511627776 := root129_rup_cert (1710604087416 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082F03AtanValue.lo = N3.frac (855302043707) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G010082F03AtanValue.hi = N3.frac (213825510927) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710604087414 : Int) * 549755813888 = (855302043707 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082F03AtanPositive.lo) = q11EdgeS001G010082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710604087416 : Int) * 137438953472 = (213825510927 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082F03AtanPositive.hi) = q11EdgeS001G010082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082F03 : EV := ⟨⟨((2592262319869 : Rat) / 549755813888), ((5184524639745 : Rat) / 1099511627776)⟩, ⟨((488045697989 : Rat) / 274877906944), ((1952182791957 : Rat) / 1099511627776)⟩, ⟨((855302043707 : Rat) / 549755813888), ((213825510927 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G010082F03AtU_exact : edge q11EdgeS001G010082F03U q11EdgeS001G010082Y = q11EdgeS001G010082F03 := by
  refine q11Edge082_exact q11EdgeS001G010082F03U q11EdgeS001G010082Y q11EdgeS001G010082F03LogArgument q11EdgeS001G010082F03AtanArgument q11EdgeS001G010082F03LogValue q11EdgeS001G010082F03AtanValue q11EdgeS001G010082F03
    q11EdgeS001G010082F03LogArgument_exact q11EdgeS001G010082F03AtanArgument_exact q11EdgeS001G010082F03LogValue_exact q11EdgeS001G010082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082F03U = N3.frac (1847322048783153932949) (312969296311169005000) := rfl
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
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (1847322048783153932949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1847322048783153932949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082F03LogValue.lo = N3.frac (488045697989) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G010082F03LogValue.hi = N3.frac (1952182791957) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (488045697989 : Int) * (274877906944 : Int) = (488045697989 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.lo) = N3.frac (488045697989) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1952182791957 : Int) * (1099511627776 : Int) = (1952182791957 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.hi) = N3.frac (1952182791957) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082F03AtanValue.lo = N3.frac (855302043707) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G010082F03AtanValue.hi = N3.frac (213825510927) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((488045697989 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (213167791045 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.lo) - (1 : Rat)) = N3.frac (213167791045) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (17205669021550135244849414144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1847322048783153932949 : Int) * (213167791045 : Int) * (17205669021550135244849414144000 : Int) = (78757912097565730818988474528341 : Int) * 312969296311169005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.lo) - (1 : Rat))) = N3.frac (78757912097565730818988474528341) (17205669021550135244849414144000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (855302043707 : Int) * (1075354313846883452803088384 : Int) = (148246207048662901984140625 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082F03AtanValue.lo) = N3.frac (148246207048662901984140625) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (17205669021550135244849414144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (17205669021550135244849414144000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((78757912097565730818988474528341 : Int) * 1075354313846883452803088384 + (148246207048662901984140625 : Int) * 17205669021550135244849414144000) * (17205669021550135244849414144000 : Int) = (81129851410344337250734724528341 : Int) * 17205669021550135244849414144000 * 1075354313846883452803088384 := rfl
  have hBridge57 : ((q11EdgeS001G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F03AtanValue.lo)) = N3.frac (81129851410344337250734724528341) (17205669021550135244849414144000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1952182791957 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (852671164181 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.hi) - (1 : Rat)) = N3.frac (852671164181) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1847322048783153932949 : Int) * (852671164181 : Int) * (344113380431002704896988282880000 : Int) = (1575158241953161938428552644499769 : Int) * 312969296311169005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.hi) - (1 : Rat))) = N3.frac (1575158241953161938428552644499769) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268838578461720863200772096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (213825510927 : Int) * (268838578461720863200772096 : Int) = (37061551762209057032578125 : Int) * 62593859262233801 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082F03AtanValue.hi) = N3.frac (37061551762209057032578125) (268838578461720863200772096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268838578461720863200772096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344113380431002704896988282880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1575158241953161938428552644499769 : Int) * 268838578461720863200772096 + (37061551762209057032578125 : Int) * 344113380431002704896988282880000) * (344113380431002704896988282880000 : Int) = (1622597028208789531430252644499769 : Int) * 344113380431002704896988282880000 * 268838578461720863200772096 := rfl
  have hBridge77 : ((q11EdgeS001G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F03AtanValue.hi)) = N3.frac (1622597028208789531430252644499769) (344113380431002704896988282880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (17205669021550135244849414144000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5184524639738 : Int) * 17205669021550135244849414144000 ≤ (81129851410344337250734724528341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9229686611164333141205100527616 rfl
  have hInt80 : (81129851410344337250734724528341 : Int) * 1099511627776 < ((5184524639738 : Int)+1) * 17205669021550135244849414144000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7975982410385802103644313616383 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F03AtanValue.lo))) = N3.frac (5184524639738) 1099511627776 := root129_rdn_cert (5184524639738 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344113380431002704896988282880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5184524639745 : Int)-1) * 344113380431002704896988282880000 < (1622597028208789531430252644499769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 212049238717676635848503663263743 rfl
  have hInt84 : (1622597028208789531430252644499769 : Int) * 1099511627776 ≤ (5184524639745 : Int) * 344113380431002704896988282880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132064141713326069048484619616256 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F03AtanValue.hi))) = N3.frac (5184524639745) 1099511627776 := root129_rup_cert (5184524639745 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082F03.g.lo = N3.frac (2592262319869) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5184524639738 : Int) * 549755813888 = (2592262319869 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F03AtanValue.lo))) = q11EdgeS001G010082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082F03.g.hi = N3.frac (5184524639745) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5184524639745 : Int) * 1099511627776 = (5184524639745 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082F03AtanValue.hi))) = q11EdgeS001G010082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082F03.l.lo = N3.frac (488045697989) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (488045697989 : Int) * 274877906944 = (488045697989 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.lo) = q11EdgeS001G010082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082F03.l.hi = N3.frac (1952182791957) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1952182791957 : Int) * 1099511627776 = (1952182791957 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082F03LogValue.hi) = q11EdgeS001G010082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082F03.a.lo = N3.frac (855302043707) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (855302043707 : Int) * 549755813888 = (855302043707 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G010082F03AtanValue.lo = q11EdgeS001G010082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082F03.a.hi = N3.frac (213825510927) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213825510927 : Int) * 137438953472 = (213825510927 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G010082F03AtanValue.hi = q11EdgeS001G010082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082F03_exact : edge (q11EdgeS001G010082X + frequencyEdge 3) q11EdgeS001G010082Y = q11EdgeS001G010082F03 := by
  rw [q11EdgeS001G010082F03U_exact]
  exact q11EdgeS001G010082F03AtU_exact

end Li2Lean.P0.Q11Data
end
