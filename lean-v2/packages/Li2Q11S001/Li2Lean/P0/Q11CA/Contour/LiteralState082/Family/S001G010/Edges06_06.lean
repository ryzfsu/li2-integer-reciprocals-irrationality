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
def q11EdgeS001G010082P06U : Rat := ((438960215382893410449 : Rat) / 312969296311169005000)
def q11EdgeS001G010082P06LogArgument : Rat := ((193455144684434103667316186835266382381601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082P06AtanArgument : Rat := ((438960215382893410449 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082P06U_exact : q11EdgeS001G010082X - pinnedEdge 6 = q11EdgeS001G010082P06U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (32 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (438960215382893410449 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 6) = N3.frac (438960215382893410449) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P06U = N3.frac (438960215382893410449) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (438960215382893410449 : Int) * 312969296311169005000 = (438960215382893410449 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 6) = q11EdgeS001G010082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P06LogArgument_exact : q11EdgeS001G010082P06U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P06LogArgument := by
  have hBridge1 : q11EdgeS001G010082P06U = N3.frac (438960215382893410449) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (438960215382893410449 : Int) * (438960215382893410449 : Int) * (97949780433508304960567109672690025000000 : Int) = (192686070688996172692159936835266382381601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082P06U * q11EdgeS001G010082P06U) = N3.frac (192686070688996172692159936835266382381601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06U ^ 2) = (q11EdgeS001G010082P06U * q11EdgeS001G010082P06U) := pow_two q11EdgeS001G010082P06U
  have hBridge8 : (q11EdgeS001G010082P06U ^ 2) = N3.frac (192686070688996172692159936835266382381601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((192686070688996172692159936835266382381601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (193455144684434103667316186835266382381601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P06U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (193455144684434103667316186835266382381601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P06LogArgument = N3.frac (193455144684434103667316186835266382381601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (193455144684434103667316186835266382381601 : Int) * 97949780433508304960567109672690025000000 = (193455144684434103667316186835266382381601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082P06U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P06AtanArgument_exact : q11EdgeS001G010082P06U / q11EdgeS001G010082Y = q11EdgeS001G010082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P06U = N3.frac (438960215382893410449) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (438960215382893410449 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (438960215382893410449 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P06U / q11EdgeS001G010082Y) = N3.frac (438960215382893410449) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P06AtanArgument = N3.frac (438960215382893410449) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (438960215382893410449 : Int) * 27732183387500000000 = (438960215382893410449 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082P06U / q11EdgeS001G010082Y) = q11EdgeS001G010082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P06LogK : Int := 1
def q11EdgeS001G010082P06LogDown : Rat := ((1085792025731 : Rat) / 1099511627776)
def q11EdgeS001G010082P06LogUp : Rat := ((271448006433 : Rat) / 274877906944)
def q11EdgeS001G010082P06LogY : Rat := ((-13719602045 : Rat) / 2185303653507)
theorem q11EdgeS001G010082P06LogK_exact : logRed q11EdgeS001G010082P06LogArgument = q11EdgeS001G010082P06LogK := by
  have hBridge1 : q11EdgeS001G010082P06LogArgument = N3.frac (193455144684434103667316186835266382381601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-36816839904435829250807518224845309821599 : Int) * 193455144684434103667316186835266382381601 + (72714885720149382187348367501093068763122 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P06LogArgument.num = (193455144684434103667316186835266382381601 : Int) ∧ q11EdgeS001G010082P06LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-36816839904435829250807518224845309821599) (72714885720149382187348367501093068763122) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 193455144684434103667316186835266382381601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (193455144684434103667316186835266382381601 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 193455144684434103667316186835266382381601 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (195899560867016609921134219345380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (193455144684434103667316186835266382381601 : Int) * 1 * (195899560867016609921134219345380050000000 : Int) = (193455144684434103667316186835266382381601 : Int) * 97949780433508304960567109672690025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P06LogArgument / pow2z (1 : Int)) = N3.frac (193455144684434103667316186835266382381601) (195899560867016609921134219345380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (195899560867016609921134219345380050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195899560867016609921134219345380049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (193455144684434103667316186835266382381601 : Int) * 3 ≤ (4 : Int) * 195899560867016609921134219345380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 203232809414764128682588316875721052855197 rfl
  have hBridge42 : (q11EdgeS001G010082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (195899560867016609921134219345380050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 195899560867016609921134219345380049999999 rfl
  have hInt45 : (2 : Int) * 195899560867016609921134219345380050000000 ≤ (193455144684434103667316186835266382381601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188566312319269091159680121815039047144803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G010082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 193455144684434103667316186835266382381601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G010082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G010082P06LogDown_exact : rdn (q11EdgeS001G010082P06LogArgument / pow2z q11EdgeS001G010082P06LogK) = q11EdgeS001G010082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogArgument = N3.frac (193455144684434103667316186835266382381601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195899560867016609921134219345380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193455144684434103667316186835266382381601 : Int) * 1 * (195899560867016609921134219345380050000000 : Int) = (193455144684434103667316186835266382381601 : Int) * 97949780433508304960567109672690025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P06LogArgument / pow2z q11EdgeS001G010082P06LogK) = N3.frac (193455144684434103667316186835266382381601) (195899560867016609921134219345380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195899560867016609921134219345380050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1085792025731 : Int) * 195899560867016609921134219345380050000000 ≤ (193455144684434103667316186835266382381601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12435583965795584353588829390896552949376 rfl
  have hInt18 : (193455144684434103667316186835266382381601 : Int) * 1099511627776 < ((1085792025731 : Int)+1) * 195899560867016609921134219345380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183463976901221025567545389954483497050623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P06LogArgument / pow2z q11EdgeS001G010082P06LogK)) = N3.frac (1085792025731) 1099511627776 := root129_rdn_cert (1085792025731 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P06LogDown = N3.frac (1085792025731) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085792025731 : Int) * 1099511627776 = (1085792025731 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P06LogArgument / pow2z q11EdgeS001G010082P06LogK)) = q11EdgeS001G010082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P06LogUp_exact : rup (q11EdgeS001G010082P06LogArgument / pow2z q11EdgeS001G010082P06LogK) = q11EdgeS001G010082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G010082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogArgument = N3.frac (193455144684434103667316186835266382381601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195899560867016609921134219345380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (193455144684434103667316186835266382381601 : Int) * 1 * (195899560867016609921134219345380050000000 : Int) = (193455144684434103667316186835266382381601 : Int) * 97949780433508304960567109672690025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P06LogArgument / pow2z q11EdgeS001G010082P06LogK) = N3.frac (193455144684434103667316186835266382381601) (195899560867016609921134219345380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195899560867016609921134219345380050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1085792025732 : Int)-1) * 195899560867016609921134219345380050000000 < (193455144684434103667316186835266382381601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12435583965795584353588829390896552949375 rfl
  have hInt18 : (193455144684434103667316186835266382381601 : Int) * 1099511627776 ≤ (1085792025732 : Int) * 195899560867016609921134219345380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 183463976901221025567545389954483497050624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P06LogArgument / pow2z q11EdgeS001G010082P06LogK)) = N3.frac (1085792025732) 1099511627776 := root129_rup_cert (1085792025732 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P06LogUp = N3.frac (271448006433) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1085792025732 : Int) * 274877906944 = (271448006433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P06LogArgument / pow2z q11EdgeS001G010082P06LogK)) = q11EdgeS001G010082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P06LogY_exact : logCoordinate q11EdgeS001G010082P06LogDown = q11EdgeS001G010082P06LogY := by
  have hBridge1 : q11EdgeS001G010082P06LogDown = N3.frac (1085792025731) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1085792025731 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-13719602045 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P06LogDown - (1 : Rat)) = N3.frac (-13719602045) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1085792025731 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2185303653507 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P06LogDown + (1 : Rat)) = N3.frac (2185303653507) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-13719602045 : Int) * 1099511627776 * (2185303653507 : Int) = (-13719602045 : Int) * 1099511627776 * (2185303653507 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P06LogDown - (1 : Rat)) / (q11EdgeS001G010082P06LogDown + (1 : Rat))) = N3.frac (-13719602045) (2185303653507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P06LogDown = ((q11EdgeS001G010082P06LogDown - (1 : Rat)) / (q11EdgeS001G010082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P06LogDown = N3.frac (-13719602045) (2185303653507) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt23 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-13719602045 : Int) * 2185303653507 = (-13719602045 : Int) * 2185303653507 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P06LogDown = q11EdgeS001G010082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P06LogH0 : Rat := ((63751894432431661877144471585111579979851884751777423391788454693637784750444263655426978306664470805723334554021916813125716 : Rat) / 63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391)
def q11EdgeS001G010082P06LogH1 : Rat := ((4449926329162777961016061205937753597976542134051946040171804114259772430239418532196420392657711333 : Rat) / 13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559)
def q11EdgeS001G010082P06LogH2 : Rat := ((2795454632515951903872003739310284428595533301369070261456264062542893475616 : Rat) / 13976879653326711874336741787728737832794358157415635841316594622579881379955)
def q11EdgeS001G010082P06LogH3 : Rat := ((83624187600356407209879481507105268315170685612237 : Rat) / 585351368113422775769437416976575785278384462012959)
def q11EdgeS001G010082P06LogH4 : Rat := ((1945658025394960146704732 : Rat) / 17510357546113821815796513)
def q11EdgeS001G010082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P06LogP1 : Rat := ((188227480273168182025 : Rat) / 4775552058031042313399049)
def q11EdgeS001G010082P06LogP2 : Rat := ((35429584329985917112114949670843533100625 : Rat) / 22805897458964523731276782479606848777079914104401)
def q11EdgeS001G010082P06LogP3 : Rat := ((6668821385558972754825955118238486614235930260325642641265625 : Rat) / 108910750545402949670156429514769385710085907720121837724544893162960114649)
def q11EdgeS001G010082P06LogP4 : Rat := ((1255255445795583647172133546361444579344812587154966247393813389179350026375390625 : Rat) / 520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801)
def q11EdgeS001G010082P06LogP5 : Rat := ((236273569661275153141380338326908635429805993644872986279453058586292721256800164735476257230478515625 : Rat) / 2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249)
def q11EdgeS001G010082P06LogP6 : Rat := ((44473178672488697147343833431755763457032161151304064909874682119981202089853327121953736667835314400435452534101806640625 : Rat) / 11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201)
theorem q11EdgeS001G010082P06LogH6_exact : hsum (q11EdgeS001G010082P06LogY ^ 2) 6 0 = q11EdgeS001G010082P06LogH6 := by
  have hBridge1 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt2 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge6 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge8 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P06LogH5_exact : hsum (q11EdgeS001G010082P06LogY ^ 2) 5 1 = q11EdgeS001G010082P06LogH5 := by
  have hBridge1 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt2 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge6 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge8 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188227480273168182025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4775552058031042313399049 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH6)) = q11EdgeS001G010082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 5 0 q11EdgeS001G010082P06LogH6 q11EdgeS001G010082P06LogH5 q11EdgeS001G010082P06LogH6_exact hBridge32
theorem q11EdgeS001G010082P06LogH4_exact : hsum (q11EdgeS001G010082P06LogY ^ 2) 4 2 = q11EdgeS001G010082P06LogH4 := by
  have hBridge1 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt2 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge6 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge8 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogH4 = N3.frac (1945658025394960146704732) (17510357546113821815796513) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52531072638341465447389539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188227480273168182025 : Int) * (1 : Int) * (52531072638341465447389539 : Int) = (188227480273168182025 : Int) * 4775552058031042313399049 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH5) = N3.frac (188227480273168182025) (52531072638341465447389539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52531072638341465447389539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17510357546113821815796513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52531072638341465447389539 + (188227480273168182025 : Int) * 9) * (17510357546113821815796513 : Int) = (1945658025394960146704732 : Int) * 9 * 52531072638341465447389539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH5)) = N3.frac (1945658025394960146704732) (17510357546113821815796513) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17510357546113821815796513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17510357546113821815796513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1945658025394960146704732 : Int) * 17510357546113821815796513 = (1945658025394960146704732 : Int) * 17510357546113821815796513 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH5)) = q11EdgeS001G010082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 4 1 q11EdgeS001G010082P06LogH5 q11EdgeS001G010082P06LogH4 q11EdgeS001G010082P06LogH5_exact hBridge32
theorem q11EdgeS001G010082P06LogH3_exact : hsum (q11EdgeS001G010082P06LogY ^ 2) 3 3 = q11EdgeS001G010082P06LogH3 := by
  have hBridge1 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt2 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge6 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge8 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogH3 = N3.frac (83624187600356407209879481507105268315170685612237) (585351368113422775769437416976575785278384462012959) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P06LogH4 = N3.frac (1945658025394960146704732) (17510357546113821815796513) := rfl
  have hInt19 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17510357546113821815796513 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83621624016203253681348202425225112182626351716137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188227480273168182025 : Int) * (1945658025394960146704732 : Int) * (83621624016203253681348202425225112182626351716137 : Int) = (366226307593361218754154554308018934904842300 : Int) * 4775552058031042313399049 * 17510357546113821815796513 := rfl
  have hBridge23 : ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH4) = N3.frac (366226307593361218754154554308018934904842300) (83621624016203253681348202425225112182626351716137) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83621624016203253681348202425225112182626351716137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (585351368113422775769437416976575785278384462012959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83621624016203253681348202425225112182626351716137 + (366226307593361218754154554308018934904842300 : Int) * 7) * (585351368113422775769437416976575785278384462012959 : Int) = (83624187600356407209879481507105268315170685612237 : Int) * 7 * 83621624016203253681348202425225112182626351716137 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH4)) = N3.frac (83624187600356407209879481507105268315170685612237) (585351368113422775769437416976575785278384462012959) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (585351368113422775769437416976575785278384462012959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (585351368113422775769437416976575785278384462012959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (83624187600356407209879481507105268315170685612237 : Int) * 585351368113422775769437416976575785278384462012959 = (83624187600356407209879481507105268315170685612237 : Int) * 585351368113422775769437416976575785278384462012959 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH4)) = q11EdgeS001G010082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 3 2 q11EdgeS001G010082P06LogH4 q11EdgeS001G010082P06LogH3 q11EdgeS001G010082P06LogH4_exact hBridge32
theorem q11EdgeS001G010082P06LogH2_exact : hsum (q11EdgeS001G010082P06LogY ^ 2) 2 4 = q11EdgeS001G010082P06LogH2 := by
  have hBridge1 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt2 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge6 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge8 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogH2 = N3.frac (2795454632515951903872003739310284428595533301369070261456264062542893475616) (13976879653326711874336741787728737832794358157415635841316594622579881379955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P06LogH3 = N3.frac (83624187600356407209879481507105268315170685612237) (585351368113422775769437416976575785278384462012959) := rfl
  have hInt19 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (585351368113422775769437416976575785278384462012959 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2795375930665342374867348357545747566558871631483127168263318924515976275991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188227480273168182025 : Int) * (83624187600356407209879481507105268315170685612237 : Int) * (2795375930665342374867348357545747566558871631483127168263318924515976275991 : Int) = (15740370121905800931076352907372407332333977188618638589027605383439925 : Int) * 4775552058031042313399049 * 585351368113422775769437416976575785278384462012959 := rfl
  have hBridge23 : ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH3) = N3.frac (15740370121905800931076352907372407332333977188618638589027605383439925) (2795375930665342374867348357545747566558871631483127168263318924515976275991) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2795375930665342374867348357545747566558871631483127168263318924515976275991 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13976879653326711874336741787728737832794358157415635841316594622579881379955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2795375930665342374867348357545747566558871631483127168263318924515976275991 + (15740370121905800931076352907372407332333977188618638589027605383439925 : Int) * 5) * (13976879653326711874336741787728737832794358157415635841316594622579881379955 : Int) = (2795454632515951903872003739310284428595533301369070261456264062542893475616 : Int) * 5 * 2795375930665342374867348357545747566558871631483127168263318924515976275991 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH3)) = N3.frac (2795454632515951903872003739310284428595533301369070261456264062542893475616) (13976879653326711874336741787728737832794358157415635841316594622579881379955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13976879653326711874336741787728737832794358157415635841316594622579881379955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13976879653326711874336741787728737832794358157415635841316594622579881379955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2795454632515951903872003739310284428595533301369070261456264062542893475616 : Int) * 13976879653326711874336741787728737832794358157415635841316594622579881379955 = (2795454632515951903872003739310284428595533301369070261456264062542893475616 : Int) * 13976879653326711874336741787728737832794358157415635841316594622579881379955 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH3)) = q11EdgeS001G010082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 2 3 q11EdgeS001G010082P06LogH3 q11EdgeS001G010082P06LogH2 q11EdgeS001G010082P06LogH3_exact hBridge32
theorem q11EdgeS001G010082P06LogH1_exact : hsum (q11EdgeS001G010082P06LogY ^ 2) 1 5 = q11EdgeS001G010082P06LogH1 := by
  have hBridge1 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt2 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge6 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge8 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogH1 = N3.frac (4449926329162777961016061205937753597976542134051946040171804114259772430239418532196420392657711333) (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P06LogH2 = N3.frac (2795454632515951903872003739310284428595533301369070261456264062542893475616) (13976879653326711874336741787728737832794358157415635841316594622579881379955) := rfl
  have hInt19 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13976879653326711874336741787728737832794358157415635841316594622579881379955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188227480273168182025 : Int) * (2795454632515951903872003739310284428595533301369070261456264062542893475616 : Int) * (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 : Int) = (105236276339286589312955307958800919167833919463577680245437816318702062767364847399451277400480 : Int) * 4775552058031042313399049 * 13976879653326711874336741787728737832794358157415635841316594622579881379955 := rfl
  have hBridge23 : ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH2) = N3.frac (105236276339286589312955307958800919167833919463577680245437816318702062767364847399451277400480) (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 + (105236276339286589312955307958800919167833919463577680245437816318702062767364847399451277400480 : Int) * 3) * (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 : Int) = (4449926329162777961016061205937753597976542134051946040171804114259772430239418532196420392657711333 : Int) * 3 * 13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH2)) = N3.frac (4449926329162777961016061205937753597976542134051946040171804114259772430239418532196420392657711333) (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4449926329162777961016061205937753597976542134051946040171804114259772430239418532196420392657711333 : Int) * 13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 = (4449926329162777961016061205937753597976542134051946040171804114259772430239418532196420392657711333 : Int) * 13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH2)) = q11EdgeS001G010082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 1 4 q11EdgeS001G010082P06LogH2 q11EdgeS001G010082P06LogH1 q11EdgeS001G010082P06LogH2_exact hBridge32
theorem q11EdgeS001G010082P06LogH0_exact : hsum (q11EdgeS001G010082P06LogY ^ 2) 0 6 = q11EdgeS001G010082P06LogH0 := by
  have hBridge1 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt2 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge6 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge8 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P06LogH0 = N3.frac (63751894432431661877144471585111579979851884751777423391788454693637784750444263655426978306664470805723334554021916813125716) (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P06LogH1 = N3.frac (4449926329162777961016061205937753597976542134051946040171804114259772430239418532196420392657711333) (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559) := rfl
  have hInt19 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (188227480273168182025 : Int) * (4449926329162777961016061205937753597976542134051946040171804114259772430239418532196420392657711333 : Int) * (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 : Int) = (837598420339538490884169236228918158060202910678074725592301402187878378474198960339349171463761595652974502932849389325 : Int) * 4775552058031042313399049 * 13349463278659316023280244751889384391172122900397447387474676029330361184529953502047062824140932559 := rfl
  have hBridge23 : ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH1) = N3.frac (837598420339538490884169236228918158060202910678074725592301402187878378474198960339349171463761595652974502932849389325) (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 + (837598420339538490884169236228918158060202910678074725592301402187878378474198960339349171463761595652974502932849389325 : Int) * 1) * (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 : Int) = (63751894432431661877144471585111579979851884751777423391788454693637784750444263655426978306664470805723334554021916813125716 : Int) * 1 * 63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH1)) = N3.frac (63751894432431661877144471585111579979851884751777423391788454693637784750444263655426978306664470805723334554021916813125716) (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63751894432431661877144471585111579979851884751777423391788454693637784750444263655426978306664470805723334554021916813125716 : Int) * 63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 = (63751894432431661877144471585111579979851884751777423391788454693637784750444263655426978306664470805723334554021916813125716 : Int) * 63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P06LogY ^ 2) * q11EdgeS001G010082P06LogH1)) = q11EdgeS001G010082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 0 5 q11EdgeS001G010082P06LogH1 q11EdgeS001G010082P06LogH0 q11EdgeS001G010082P06LogH1_exact hBridge32
theorem q11EdgeS001G010082P06LogP0_exact : (q11EdgeS001G010082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P06LogP0 := by
  have hBridge1 : q11EdgeS001G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P06LogP1_exact : (q11EdgeS001G010082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P06LogP1 := by
  have hBridge1 : q11EdgeS001G010082P06LogP1 = N3.frac (188227480273168182025) (4775552058031042313399049) := rfl
  have hBridge2 : q11EdgeS001G010082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt4 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge8 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge10 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (188227480273168182025 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 1 * 4775552058031042313399049 := rfl
  have hBridge15 : (q11EdgeS001G010082P06LogP0 * (q11EdgeS001G010082P06LogY ^ 2)) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188227480273168182025 : Int) * 4775552058031042313399049 = (188227480273168182025 : Int) * 4775552058031042313399049 := rfl
  have hBridge19 : (q11EdgeS001G010082P06LogP0 * (q11EdgeS001G010082P06LogY ^ 2)) = q11EdgeS001G010082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 0 q11EdgeS001G010082P06LogP0 q11EdgeS001G010082P06LogP1 q11EdgeS001G010082P06LogP0_exact hBridge19
theorem q11EdgeS001G010082P06LogP2_exact : (q11EdgeS001G010082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P06LogP2 := by
  have hBridge1 : q11EdgeS001G010082P06LogP2 = N3.frac (35429584329985917112114949670843533100625) (22805897458964523731276782479606848777079914104401) := rfl
  have hBridge2 : q11EdgeS001G010082P06LogP1 = N3.frac (188227480273168182025) (4775552058031042313399049) := rfl
  have hBridge3 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt4 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge8 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge10 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge9.trans hBridge8
  have hInt11 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22805897458964523731276782479606848777079914104401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188227480273168182025 : Int) * (188227480273168182025 : Int) * (22805897458964523731276782479606848777079914104401 : Int) = (35429584329985917112114949670843533100625 : Int) * 4775552058031042313399049 * 4775552058031042313399049 := rfl
  have hBridge15 : (q11EdgeS001G010082P06LogP1 * (q11EdgeS001G010082P06LogY ^ 2)) = N3.frac (35429584329985917112114949670843533100625) (22805897458964523731276782479606848777079914104401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22805897458964523731276782479606848777079914104401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22805897458964523731276782479606848777079914104401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35429584329985917112114949670843533100625 : Int) * 22805897458964523731276782479606848777079914104401 = (35429584329985917112114949670843533100625 : Int) * 22805897458964523731276782479606848777079914104401 := rfl
  have hBridge19 : (q11EdgeS001G010082P06LogP1 * (q11EdgeS001G010082P06LogY ^ 2)) = q11EdgeS001G010082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 1 q11EdgeS001G010082P06LogP1 q11EdgeS001G010082P06LogP2 q11EdgeS001G010082P06LogP1_exact hBridge19
theorem q11EdgeS001G010082P06LogP3_exact : (q11EdgeS001G010082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P06LogP3 := by
  have hBridge1 : q11EdgeS001G010082P06LogP3 = N3.frac (6668821385558972754825955118238486614235930260325642641265625) (108910750545402949670156429514769385710085907720121837724544893162960114649) := rfl
  have hBridge2 : q11EdgeS001G010082P06LogP2 = N3.frac (35429584329985917112114949670843533100625) (22805897458964523731276782479606848777079914104401) := rfl
  have hBridge3 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt4 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge8 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge10 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge9.trans hBridge8
  have hInt11 : (22805897458964523731276782479606848777079914104401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108910750545402949670156429514769385710085907720121837724544893162960114649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35429584329985917112114949670843533100625 : Int) * (188227480273168182025 : Int) * (108910750545402949670156429514769385710085907720121837724544893162960114649 : Int) = (6668821385558972754825955118238486614235930260325642641265625 : Int) * 22805897458964523731276782479606848777079914104401 * 4775552058031042313399049 := rfl
  have hBridge15 : (q11EdgeS001G010082P06LogP2 * (q11EdgeS001G010082P06LogY ^ 2)) = N3.frac (6668821385558972754825955118238486614235930260325642641265625) (108910750545402949670156429514769385710085907720121837724544893162960114649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108910750545402949670156429514769385710085907720121837724544893162960114649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108910750545402949670156429514769385710085907720121837724544893162960114649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6668821385558972754825955118238486614235930260325642641265625 : Int) * 108910750545402949670156429514769385710085907720121837724544893162960114649 = (6668821385558972754825955118238486614235930260325642641265625 : Int) * 108910750545402949670156429514769385710085907720121837724544893162960114649 := rfl
  have hBridge19 : (q11EdgeS001G010082P06LogP2 * (q11EdgeS001G010082P06LogY ^ 2)) = q11EdgeS001G010082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 2 q11EdgeS001G010082P06LogP2 q11EdgeS001G010082P06LogP3 q11EdgeS001G010082P06LogP2_exact hBridge19
theorem q11EdgeS001G010082P06LogP4_exact : (q11EdgeS001G010082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P06LogP4 := by
  have hBridge1 : q11EdgeS001G010082P06LogP4 = N3.frac (1255255445795583647172133546361444579344812587154966247393813389179350026375390625) (520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801) := rfl
  have hBridge2 : q11EdgeS001G010082P06LogP3 = N3.frac (6668821385558972754825955118238486614235930260325642641265625) (108910750545402949670156429514769385710085907720121837724544893162960114649) := rfl
  have hBridge3 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt4 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge8 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge10 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge9.trans hBridge8
  have hInt11 : (108910750545402949670156429514769385710085907720121837724544893162960114649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6668821385558972754825955118238486614235930260325642641265625 : Int) * (188227480273168182025 : Int) * (520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801 : Int) = (1255255445795583647172133546361444579344812587154966247393813389179350026375390625 : Int) * 108910750545402949670156429514769385710085907720121837724544893162960114649 * 4775552058031042313399049 := rfl
  have hBridge15 : (q11EdgeS001G010082P06LogP3 * (q11EdgeS001G010082P06LogY ^ 2)) = N3.frac (1255255445795583647172133546361444579344812587154966247393813389179350026375390625) (520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1255255445795583647172133546361444579344812587154966247393813389179350026375390625 : Int) * 520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801 = (1255255445795583647172133546361444579344812587154966247393813389179350026375390625 : Int) * 520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801 := rfl
  have hBridge19 : (q11EdgeS001G010082P06LogP3 * (q11EdgeS001G010082P06LogY ^ 2)) = q11EdgeS001G010082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 3 q11EdgeS001G010082P06LogP3 q11EdgeS001G010082P06LogP4 q11EdgeS001G010082P06LogP3_exact hBridge19
theorem q11EdgeS001G010082P06LogP5_exact : (q11EdgeS001G010082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P06LogP5 := by
  have hBridge1 : q11EdgeS001G010082P06LogP5 = N3.frac (236273569661275153141380338326908635429805993644872986279453058586292721256800164735476257230478515625) (2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249) := rfl
  have hBridge2 : q11EdgeS001G010082P06LogP4 = N3.frac (1255255445795583647172133546361444579344812587154966247393813389179350026375390625) (520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801) := rfl
  have hBridge3 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt4 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge8 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge10 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge9.trans hBridge8
  have hInt11 : (520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1255255445795583647172133546361444579344812587154966247393813389179350026375390625 : Int) * (188227480273168182025 : Int) * (2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249 : Int) = (236273569661275153141380338326908635429805993644872986279453058586292721256800164735476257230478515625 : Int) * 520108958908804520387542003320365625630082710405095352758753611532351734462205980599236213927568801 * 4775552058031042313399049 := rfl
  have hBridge15 : (q11EdgeS001G010082P06LogP4 * (q11EdgeS001G010082P06LogY ^ 2)) = N3.frac (236273569661275153141380338326908635429805993644872986279453058586292721256800164735476257230478515625) (2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (236273569661275153141380338326908635429805993644872986279453058586292721256800164735476257230478515625 : Int) * 2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249 = (236273569661275153141380338326908635429805993644872986279453058586292721256800164735476257230478515625 : Int) * 2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249 := rfl
  have hBridge19 : (q11EdgeS001G010082P06LogP4 * (q11EdgeS001G010082P06LogY ^ 2)) = q11EdgeS001G010082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 4 q11EdgeS001G010082P06LogP4 q11EdgeS001G010082P06LogP5 q11EdgeS001G010082P06LogP4_exact hBridge19
theorem q11EdgeS001G010082P06LogP6_exact : (q11EdgeS001G010082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P06LogP6 := by
  have hBridge1 : q11EdgeS001G010082P06LogP6 = N3.frac (44473178672488697147343833431755763457032161151304064909874682119981202089853327121953736667835314400435452534101806640625) (11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201) := rfl
  have hBridge2 : q11EdgeS001G010082P06LogP5 = N3.frac (236273569661275153141380338326908635429805993644872986279453058586292721256800164735476257230478515625) (2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249) := rfl
  have hBridge3 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hInt4 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge8 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge10 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge9.trans hBridge8
  have hInt11 : (2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (236273569661275153141380338326908635429805993644872986279453058586292721256800164735476257230478515625 : Int) * (188227480273168182025 : Int) * (11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201 : Int) = (44473178672488697147343833431755763457032161151304064909874682119981202089853327121953736667835314400435452534101806640625 : Int) * 2483807409117324246960529379839299392014045112293509557807643989307880397612952835966232686655571703017961619981259115470249 * 4775552058031042313399049 := rfl
  have hBridge15 : (q11EdgeS001G010082P06LogP5 * (q11EdgeS001G010082P06LogY ^ 2)) = N3.frac (44473178672488697147343833431755763457032161151304064909874682119981202089853327121953736667835314400435452534101806640625) (11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44473178672488697147343833431755763457032161151304064909874682119981202089853327121953736667835314400435452534101806640625 : Int) * 11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201 = (44473178672488697147343833431755763457032161151304064909874682119981202089853327121953736667835314400435452534101806640625 : Int) * 11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201 := rfl
  have hBridge19 : (q11EdgeS001G010082P06LogP5 * (q11EdgeS001G010082P06LogY ^ 2)) = q11EdgeS001G010082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06LogY ^ 2) 5 q11EdgeS001G010082P06LogP5 q11EdgeS001G010082P06LogP6 q11EdgeS001G010082P06LogP5_exact hBridge19
def q11EdgeS001G010082P06LogPositive : QI := ⟨((748317468023 : Rat) / 1099511627776), ((748317468025 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082P06LogPositive_exact : logPos q11EdgeS001G010082P06LogArgument q11EdgeS001G010082P06LogK = q11EdgeS001G010082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P06LogArgument q11EdgeS001G010082P06LogK q11EdgeS001G010082P06LogDown q11EdgeS001G010082P06LogUp q11EdgeS001G010082P06LogY q11EdgeS001G010082P06LogH0 q11EdgeS001G010082P06LogP6 q11EdgeS001G010082P06LogPositive
    q11EdgeS001G010082P06LogDown_exact q11EdgeS001G010082P06LogUp_exact q11EdgeS001G010082P06LogY_exact q11EdgeS001G010082P06LogH0_exact q11EdgeS001G010082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P06LogDown = N3.frac (1085792025731) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082P06LogUp = N3.frac (271448006433) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G010082P06LogY = N3.frac (-13719602045) (2185303653507) := rfl
  have hBridge7 : q11EdgeS001G010082P06LogH0 = N3.frac (63751894432431661877144471585111579979851884751777423391788454693637784750444263655426978306664470805723334554021916813125716) (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391) := rfl
  have hBridge8 : q11EdgeS001G010082P06LogP6 = N3.frac (44473178672488697147343833431755763457032161151304064909874682119981202089853327121953736667835314400435452534101806640625) (11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1085792025731 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1085792025730 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2185303653507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2185303653506 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-13719602045 : Int) * 1 < (0 : Int) * 2185303653507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13719602044 rfl
  have hBridge16 : q11EdgeS001G010082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082P06LogY) = N3.frac (13719602045) (2185303653507) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-13719602045) (2185303653507))
  have hInt18 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-13719602045 : Int) * (63751894432431661877144471585111579979851884751777423391788454693637784750444263655426978306664470805723334554021916813125716 : Int) * (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 : Int) = (-874650621227813542612419831119541224244756976837589855350811719222222800151464934305515146924284510795044658451578252884179456075689220 : Int) * 2185303653507 * 63751056834011322338653587415875351061693824548866745317062862392235596872065789456466638957493007044127681579518983963736391 := rfl
  have hBridge22 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0) = N3.frac (-874650621227813542612419831119541224244756976837589855350811719222222800151464934305515146924284510795044658451578252884179456075689220) (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-874650621227813542612419831119541224244756976837589855350811719222222800151464934305515146924284510795044658451578252884179456075689220 : Int) * (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 : Int) = (-1749301242455627085224839662239082448489513953675179710701623438444445600302929868611030293848569021590089316903156505768358912151378440 : Int) * 1 * 139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) = N3.frac (-1749301242455627085224839662239082448489513953675179710701623438444445600302929868611030293848569021590089316903156505768358912151378440) (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25921092013570183972347744622109767201422210699032363738930039418295216232613418096901069093113437176308346011359432949954159749798846612770518782047372430605907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13719602045 : Int) * (44473178672488697147343833431755763457032161151304064909874682119981202089853327121953736667835314400435452534101806640625 : Int) * (25921092013570183972347744622109767201422210699032363738930039418295216232613418096901069093113437176308346011359432949954159749798846612770518782047372430605907 : Int) = (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125 : Int) * 2185303653507 * 11861551584362988899042356220458527095890841610841212940686712180848147402480641606214065024840237252243473792642761732062267115810874080415224393201 := rfl
  have hBridge32 : ((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) = N3.frac (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125) (25921092013570183972347744622109767201422210699032363738930039418295216232613418096901069093113437176308346011359432949954159749798846612770518782047372430605907) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2185303653507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-13719602045 : Int) * (-13719602045 : Int) * (4775552058031042313399049 : Int) = (188227480273168182025 : Int) * 2185303653507 * 2185303653507 := rfl
  have hBridge37 : (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) = N3.frac (188227480273168182025) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082P06LogY ^ 2) = (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogY) := pow_two q11EdgeS001G010082P06LogY
  have hBridge39 : (q11EdgeS001G010082P06LogY ^ 2) = N3.frac (188227480273168182025) (4775552058031042313399049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4775552058031042313399049 - (188227480273168182025 : Int) * 1) * (4775552058031042313399049 : Int) = (4775363830550769145217024 : Int) * 1 * 4775552058031042313399049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2)) = N3.frac (4775363830550769145217024) (4775552058031042313399049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25921092013570183972347744622109767201422210699032363738930039418295216232613418096901069093113437176308346011359432949954159749798846612770518782047372430605907 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4775552058031042313399049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25920070338635777562834326367829027738991242324140949726283119333015309751290732273185821784176011214976674867578325221776737510071795937719427756668238621048832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4775363830550769145217024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125 : Int) * 4775552058031042313399049 * (25920070338635777562834326367829027738991242324140949726283119333015309751290732273185821784176011214976674867578325221776737510071795937719427756668238621048832 : Int) = (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125 : Int) * 25921092013570183972347744622109767201422210699032363738930039418295216232613418096901069093113437176308346011359432949954159749798846612770518782047372430605907 * (4775363830550769145217024 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))) = N3.frac (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125) (25920070338635777562834326367829027738991242324140949726283119333015309751290732273185821784176011214976674867578325221776737510071795937719427756668238621048832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25920070338635777562834326367829027738991242324140949726283119333015309751290732273185821784176011214976674867578325221776737510071795937719427756668238621048832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125 : Int) * (12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416 : Int) = (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125 : Int) * 1 * 25920070338635777562834326367829027738991242324140949726283119333015309751290732273185821784176011214976674867578325221776737510071795937719427756668238621048832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2)))) = N3.frac (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125) (12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G010082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G010082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G010082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271448006433 : Int) * 1099511627776 - (1085792025731 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G010082P06LogUp - q11EdgeS001G010082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1085792025731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1085792025731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1085792025731 : Int) = (1 : Int) * 1099511627776 * (1085792025731 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082P06LogUp - q11EdgeS001G010082P06LogDown) / q11EdgeS001G010082P06LogDown) = N3.frac (1) (1085792025731) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1749301242455627085224839662239082448489513953675179710701623438444445600302929868611030293848569021590089316903156505768358912151378440 : Int) * 12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416 - (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125 : Int) * 139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237) * (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) = (-1790046403277169238454012261772429205757562367398125257495863093670850287583187028892178765499080222648034850512713464252250790015894874813379865985684035408495 : Int) * 139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 * 12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) = N3.frac (-1790046403277169238454012261772429205757562367398125257495863093670850287583187028892178765499080222648034850512713464252250790015894874813379865985684035408495) (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1790046403277169238454012261772429205757562367398125257495863093670850287583187028892178765499080222648034850512713464252250790015894874813379865985684035408495 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576) * (67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 : Int) = (46265260605810899329279108453770397018221531189472471487126346508983144907966885050672830268787548205653275796735286149709368123396468512312185356331629916271802814127615470021 : Int) * 142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) + ((q11EdgeS001G010082P06LogK : Rat) * L2.lo)) = N3.frac (46265260605810899329279108453770397018221531189472471487126346508983144907966885050672830268787548205653275796735286149709368123396468512312185356331629916271802814127615470021) (67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1749301242455627085224839662239082448489513953675179710701623438444445600302929868611030293848569021590089316903156505768358912151378440 : Int) * 12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416 + (610154313062726314622084123468455740265634707762200803354329429507019035553509980532410449983424865171432183477363578624913330078125 : Int) * 139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237) * (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) = (-1790046403277169238454012248349034318377583445712274541189836807826886716814769355096931316344661440470815278799683564616903756244386838311381136237590773689745 : Int) * 139315417414297343164863928107164603687625746142458344597873556292139639914024190969682785840870165966935909325516380199617679650950673237 * 12960035169317888781417163183914513869495621162070474863141559666507654875645366136592910892088005607488337433789162610888368755035897968859713878334119310524416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) = N3.frac (-1790046403277169238454012248349034318377583445712274541189836807826886716814769355096931316344661440470815278799683564616903756244386838311381136237590773689745) (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1085792025731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1790046403277169238454012248349034318377583445712274541189836807826886716814769355096931316344661440470815278799683564616903756244386838311381136237590773689745 : Int) * 1085792025731 + (1 : Int) * 142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576) * (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) = (-1790046403145873020132166275127487228272451452596373412872881727322530468220200992974848540141475097848305369293471297196133539005787183369194090891850531663249 : Int) * 142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 * 1085792025731 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) + ((q11EdgeS001G010082P06LogUp - q11EdgeS001G010082P06LogDown) / q11EdgeS001G010082P06LogDown)) = N3.frac (-1790046403145873020132166275127487228272451452596373412872881727322530468220200992974848540141475097848305369293471297196133539005787183369194090891850531663249) (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1790046403145873020132166275127487228272451452596373412872881727322530468220200992974848540141475097848305369293471297196133539005787183369194090891850531663249 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576) * (67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 : Int) = (46265260605873506244974492657446353150195131438679401407889091984337861706204467825907488714617752288286414215425114177786726828336209875915757167721185075555775960881725478459 : Int) * 142560386862496776595588795023059652564451832782775223494557156331584203632099027502522019812968061682371711771680788719772056305394877657456852661675312415768576 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) + ((q11EdgeS001G010082P06LogUp - q11EdgeS001G010082P06LogDown) / q11EdgeS001G010082P06LogDown)) + ((q11EdgeS001G010082P06LogK : Rat) * L2.hi)) = N3.frac (46265260605873506244974492657446353150195131438679401407889091984337861706204467825907488714617752288286414215425114177786726828336209875915757167721185075555775960881725478459) (67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (748317468023 : Int) * 67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 ≤ (46265260605810899329279108453770397018221531189472471487126346508983144907966885050672830268787548205653275796735286149709368123396468512312185356331629916271802814127615470021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17086246288573054171337388335559092047303378737830961721235374117001326029184942193630388593696924115662836504335886078914592882696418520725363858313479587552054836189038903296 rfl
  have hInt115 : (46265260605810899329279108453770397018221531189472471487126346508983144907966885050672830268787548205653275796735286149709368123396468512312185356331629916271802814127615470021 : Int) * 1099511627776 < ((748317468023 : Int)+1) * 67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50891843455278024146108745765860191135056236961353085736725306049044913648291477018006164127788243236237126765699280051042633062487753946247393796675435100447945163810961096703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) + ((q11EdgeS001G010082P06LogK : Rat) * L2.lo))) = N3.frac (748317468023) 1099511627776 := root129_rdn_cert (748317468023 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((748317468025 : Int)-1) * 67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 < (46265260605873506244974492657446353150195131438679401407889091984337861706204467825907488714617752288286414215425114177786726828336209875915757167721185075555775960881725478459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17945188330988664607359303733601698329574533276051891369318251780650691529507371128147846474454591736938309639145621267895685625713369562391255832184838115836481032027514077183 rfl
  have hInt119 : (46265260605873506244974492657446353150195131438679401407889091984337861706204467825907488714617752288286414215425114177786726828336209875915757167721185075555775960881725478459 : Int) * 1099511627776 ≤ (748317468025 : Int) * 67978089743851078317446134101419283182359615699184047457960680166046239677476419211636552721485167351899963270035166129957225945184172466972757654988914688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50032901412862413710086830367817584852785082423132156088642428385395548147969048083488706247030575614961653630889544862061540319470802904581501822804076572163518967972485922816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) + ((q11EdgeS001G010082P06LogUp - q11EdgeS001G010082P06LogDown) / q11EdgeS001G010082P06LogDown)) + ((q11EdgeS001G010082P06LogK : Rat) * L2.hi))) = N3.frac (748317468025) 1099511627776 := root129_rup_cert (748317468025 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082P06LogPositive.lo = N3.frac (748317468023) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G010082P06LogPositive.hi = N3.frac (748317468025) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (748317468023 : Int) * 1099511627776 = (748317468023 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) + ((q11EdgeS001G010082P06LogK : Rat) * L2.lo))) = q11EdgeS001G010082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (748317468025 : Int) * 1099511627776 = (748317468025 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082P06LogY * q11EdgeS001G010082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P06LogY) * q11EdgeS001G010082P06LogP6) / ((1 : Rat) - (q11EdgeS001G010082P06LogY ^ 2))))) + ((q11EdgeS001G010082P06LogUp - q11EdgeS001G010082P06LogDown) / q11EdgeS001G010082P06LogDown)) + ((q11EdgeS001G010082P06LogK : Rat) * L2.hi))) = q11EdgeS001G010082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082P06LogValue : QI := ⟨((748317468023 : Rat) / 1099511627776), ((748317468025 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G010082P06LogValue_exact : logI q11EdgeS001G010082P06LogArgument = q11EdgeS001G010082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P06LogArgument q11EdgeS001G010082P06LogK q11EdgeS001G010082P06LogPositive q11EdgeS001G010082P06LogValue q11EdgeS001G010082P06LogK_exact q11EdgeS001G010082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P06LogArgument = N3.frac (193455144684434103667316186835266382381601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (193455144684434103667316186835266382381601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193455144684434103667316186835266382381600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P06LogPositive.lo = N3.frac (748317468023) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082P06LogPositive.hi = N3.frac (748317468025) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G010082P06LogValue.lo = N3.frac (748317468023) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082P06LogValue.hi = N3.frac (748317468025) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (748317468023 : Int) * 1099511627776 = (748317468023 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082P06LogPositive.lo = q11EdgeS001G010082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (748317468025 : Int) * 1099511627776 = (748317468025 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G010082P06LogPositive.hi = q11EdgeS001G010082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P06AtanMagnitude : Rat := ((438960215382893410449 : Rat) / 27732183387500000000)
def q11EdgeS001G010082P06AtanReduced : Rat := ((27732183387500000000 : Rat) / 438960215382893410449)
def q11EdgeS001G010082P06AtanRatio : Rat := ((27732183387500000000 : Rat) / 438960215382893410449)
def q11EdgeS001G010082P06AtanDown : Rat := ((69463830729 : Rat) / 1099511627776)
def q11EdgeS001G010082P06AtanUp : Rat := ((34731915365 : Rat) / 549755813888)
def q11EdgeS001G010082P06AtanIndex : Nat := 0
theorem q11EdgeS001G010082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P06AtanArgument = q11EdgeS001G010082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P06AtanArgument = N3.frac (438960215382893410449) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (438960215382893410449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438960215382893410449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P06AtanMagnitude = N3.frac (438960215382893410449) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438960215382893410449 : Int) * 27732183387500000000 = (438960215382893410449 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082P06AtanArgument = q11EdgeS001G010082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P06AtanMagnitude = q11EdgeS001G010082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P06AtanMagnitude = N3.frac (438960215382893410449) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (438960215382893410449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411228031995393410448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (438960215382893410449 : Int) = (27732183387500000000 : Int) * 1 * (438960215382893410449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P06AtanMagnitude) = N3.frac (27732183387500000000) (438960215382893410449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P06AtanReduced = N3.frac (27732183387500000000) (438960215382893410449) := rfl
  have hInt14 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 438960215382893410449 = (27732183387500000000 : Int) * 438960215382893410449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P06AtanMagnitude) = q11EdgeS001G010082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P06AtanIndex_exact : atIdx q11EdgeS001G010082P06AtanReduced = q11EdgeS001G010082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P06AtanReduced = N3.frac (27732183387500000000) (438960215382893410449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (438960215382893410449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 438960215382893410448 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 438960215382893410449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217102748282893410448 rfl
  have hBridge13 : q11EdgeS001G010082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P06AtanIndex]
theorem q11EdgeS001G010082P06AtanRatio_exact : (q11EdgeS001G010082P06AtanReduced - (q11EdgeS001G010082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P06AtanReduced * ((q11EdgeS001G010082P06AtanIndex : Rat) / 4)) = q11EdgeS001G010082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P06AtanReduced = N3.frac (27732183387500000000) (438960215382893410449) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 438960215382893410449) * (438960215382893410449 : Int) = (27732183387500000000 : Int) * 438960215382893410449 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P06AtanReduced - ((q11EdgeS001G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (438960215382893410449) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 438960215382893410449 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P06AtanReduced * ((q11EdgeS001G010082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P06AtanReduced * ((q11EdgeS001G010082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (438960215382893410449 : Int) = (27732183387500000000 : Int) * 438960215382893410449 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P06AtanReduced - ((q11EdgeS001G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P06AtanReduced * ((q11EdgeS001G010082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (438960215382893410449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P06AtanRatio = N3.frac (27732183387500000000) (438960215382893410449) := rfl
  have hInt35 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (438960215382893410449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 438960215382893410449 = (27732183387500000000 : Int) * 438960215382893410449 := rfl
  have hBridge38 : ((q11EdgeS001G010082P06AtanReduced - ((q11EdgeS001G010082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P06AtanReduced * ((q11EdgeS001G010082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P06AtanDown_exact : rdn q11EdgeS001G010082P06AtanRatio = q11EdgeS001G010082P06AtanDown := by
  have hBridge1 : q11EdgeS001G010082P06AtanRatio = N3.frac (27732183387500000000) (438960215382893410449) := rfl
  have hInt2 : 0 < (438960215382893410449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69463830729 : Int) * 438960215382893410449 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49980985521144112679 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((69463830729 : Int)+1) * 438960215382893410449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 388979229861749297769 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P06AtanRatio) = N3.frac (69463830729) 1099511627776 := root129_rdn_cert (69463830729 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69463830729 : Int) * 1099511627776 = (69463830729 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P06AtanRatio) = q11EdgeS001G010082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P06AtanUp_exact : rup q11EdgeS001G010082P06AtanRatio = q11EdgeS001G010082P06AtanUp := by
  have hBridge1 : q11EdgeS001G010082P06AtanRatio = N3.frac (27732183387500000000) (438960215382893410449) := rfl
  have hInt2 : 0 < (438960215382893410449 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69463830730 : Int)-1) * 438960215382893410449 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49980985521144112678 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (69463830730 : Int) * 438960215382893410449 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 388979229861749297770 rfl
  have hBridge5 : (rup q11EdgeS001G010082P06AtanRatio) = N3.frac (69463830730) 1099511627776 := root129_rup_cert (69463830730 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P06AtanUp = N3.frac (34731915365) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69463830730 : Int) * 549755813888 = (34731915365 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P06AtanRatio) = q11EdgeS001G010082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P06AtanH0 : Rat := ((992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G010082P06AtanH1 : Rat := ((820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G010082P06AtanH2 : Rat := ((135660560143814973728618426414457604739124845186750072498010108741785486477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G010082P06AtanH3 : Rat := ((16026773546113423805515438779478781345626067198055 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G010082P06AtanH4 : Rat := ((13254757001744996439724967 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G010082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P06AtanP1 : Rat := ((4825223779547164671441 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G010082P06AtanP2 : Rat := ((23282784522707424808631059968751137481016481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G010082P06AtanP3 : Rat := ((112344645533040548790059923098378811735488169078997102201071019121 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G010082P06AtanP4 : Rat := ((542088055130824407254248559957652266644667940856153726046553225730053000354648993623361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G010082P06AtanP5 : Rat := ((2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G010082P06AtanP6 : Rat := ((12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G010082P06AtanH6_exact : hsum (-q11EdgeS001G010082P06AtanDown ^ 2) 6 0 = q11EdgeS001G010082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge8 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (-4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P06AtanH5_exact : hsum (-q11EdgeS001G010082P06AtanDown ^ 2) 5 1 = q11EdgeS001G010082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge8 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (-4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4825223779547164671441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH6)) = q11EdgeS001G010082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P06AtanDown ^ 2) 5 0 q11EdgeS001G010082P06AtanH6 q11EdgeS001G010082P06AtanH5 q11EdgeS001G010082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_7c2cfe4e173f1e64 : q11EdgeS001G010082P06AtanH4 = N3.frac (13254757001744996439724967) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanH4_exact : hsum (-q11EdgeS001G010082P06AtanDown ^ 2) 4 2 = q11EdgeS001G010082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge8 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (-4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P06AtanH4 = N3.frac (13254757001744996439724967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c2cfe4e173f1e64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4825223779547164671441 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4825223779547164671441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH5) = N3.frac (-4825223779547164671441) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4825223779547164671441 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254757001744996439724967 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH5)) = N3.frac (13254757001744996439724967) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254757001744996439724967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254757001744996439724967 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH5)) = q11EdgeS001G010082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P06AtanDown ^ 2) 4 1 q11EdgeS001G010082P06AtanH5 q11EdgeS001G010082P06AtanH4 q11EdgeS001G010082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bd304cd567712fba : q11EdgeS001G010082P06AtanH3 = N3.frac (16026773546113423805515438779478781345626067198055) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanH3_exact : hsum (-q11EdgeS001G010082P06AtanDown ^ 2) 3 3 = q11EdgeS001G010082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge8 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (-4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P06AtanH3 = N3.frac (16026773546113423805515438779478781345626067198055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd304cd567712fba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P06AtanH4 = N3.frac (13254757001744996439724967) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7c2cfe4e173f1e64
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4825223779547164671441 : Int) * (13254757001744996439724967 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7106352075215470675013482914333124369884396383 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH4) = N3.frac (-7106352075215470675013482914333124369884396383) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7106352075215470675013482914333124369884396383 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16026773546113423805515438779478781345626067198055 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH4)) = N3.frac (16026773546113423805515438779478781345626067198055) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16026773546113423805515438779478781345626067198055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16026773546113423805515438779478781345626067198055 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH4)) = q11EdgeS001G010082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P06AtanDown ^ 2) 3 2 q11EdgeS001G010082P06AtanH4 q11EdgeS001G010082P06AtanH3 q11EdgeS001G010082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a0b7f18039d6144f : q11EdgeS001G010082P06AtanH2 = N3.frac (135660560143814973728618426414457604739124845186750072498010108741785486477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanH2_exact : hsum (-q11EdgeS001G010082P06AtanDown ^ 2) 2 4 = q11EdgeS001G010082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge8 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (-4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P06AtanH2 = N3.frac (135660560143814973728618426414457604739124845186750072498010108741785486477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a0b7f18039d6144f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P06AtanH3 = N3.frac (16026773546113423805515438779478781345626067198055) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bd304cd567712fba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-4825223779547164671441 : Int) * (16026773546113423805515438779478781345626067198055 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-77332768824123929859096228549424195918282974534517455470713751549247255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH3) = N3.frac (-77332768824123929859096228549424195918282974534517455470713751549247255) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-77332768824123929859096228549424195918282974534517455470713751549247255 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135660560143814973728618426414457604739124845186750072498010108741785486477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH3)) = N3.frac (135660560143814973728618426414457604739124845186750072498010108741785486477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135660560143814973728618426414457604739124845186750072498010108741785486477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135660560143814973728618426414457604739124845186750072498010108741785486477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH3)) = q11EdgeS001G010082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P06AtanDown ^ 2) 2 3 q11EdgeS001G010082P06AtanH3 q11EdgeS001G010082P06AtanH2 q11EdgeS001G010082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_66bb739837d1539c : q11EdgeS001G010082P06AtanH1 = N3.frac (820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanH1_exact : hsum (-q11EdgeS001G010082P06AtanDown ^ 2) 1 5 = q11EdgeS001G010082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge8 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (-4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P06AtanH1 = N3.frac (820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66bb739837d1539c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P06AtanH2 = N3.frac (135660560143814973728618426414457604739124845186750072498010108741785486477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a0b7f18039d6144f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4825223779547164671441 : Int) * (135660560143814973728618426414457604739124845186750072498010108741785486477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-654592560752624336830182463761118091762533425634107235981860400588195731541899074198890053603357 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH2) = N3.frac (-654592560752624336830182463761118091762533425634107235981860400588195731541899074198890053603357) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-654592560752624336830182463761118091762533425634107235981860400588195731541899074198890053603357 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH2)) = N3.frac (820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH2)) = q11EdgeS001G010082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P06AtanDown ^ 2) 1 4 q11EdgeS001G010082P06AtanH2 q11EdgeS001G010082P06AtanH1 q11EdgeS001G010082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b1d7fa1250b86c70 : q11EdgeS001G010082P06AtanH0 = N3.frac (992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanH0_exact : hsum (-q11EdgeS001G010082P06AtanDown ^ 2) 0 6 = q11EdgeS001G010082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge8 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (-4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P06AtanH0 = N3.frac (992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1d7fa1250b86c70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P06AtanH1 = N3.frac (820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_66bb739837d1539c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-4825223779547164671441 : Int) * (820391231147292508711592809483994209846753640830408994721665437809790007230920914536243733309771689 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1319523759021296787649176022764494963693319804756286716823968939000258531470246902949473958574707923348843061562136211283 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH1) = N3.frac (-1319523759021296787649176022764494963693319804756286716823968939000258531470246902949473958574707923348843061562136211283) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1319523759021296787649176022764494963693319804756286716823968939000258531470246902949473958574707923348843061562136211283 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH1)) = N3.frac (992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P06AtanDown ^ 2)) * q11EdgeS001G010082P06AtanH1)) = q11EdgeS001G010082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P06AtanDown ^ 2) 0 5 q11EdgeS001G010082P06AtanH1 q11EdgeS001G010082P06AtanH0 q11EdgeS001G010082P06AtanH1_exact hBridge33
theorem q11EdgeS001G010082P06AtanP0_exact : (q11EdgeS001G010082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd928b5f5799190c : q11EdgeS001G010082P06AtanP1 = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanP1_exact : (q11EdgeS001G010082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P06AtanP1 = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd928b5f5799190c
  have hBridge2 : q11EdgeS001G010082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge10 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4825223779547164671441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P06AtanP0 * (q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4825223779547164671441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4825223779547164671441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P06AtanP0 * (q11EdgeS001G010082P06AtanDown ^ 2)) = q11EdgeS001G010082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06AtanDown ^ 2) 0 q11EdgeS001G010082P06AtanP0 q11EdgeS001G010082P06AtanP1 q11EdgeS001G010082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a39b9293c884a3d0 : q11EdgeS001G010082P06AtanP2 = N3.frac (23282784522707424808631059968751137481016481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanP2_exact : (q11EdgeS001G010082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P06AtanP2 = N3.frac (23282784522707424808631059968751137481016481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a39b9293c884a3d0
  have hBridge2 : q11EdgeS001G010082P06AtanP1 = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dd928b5f5799190c
  have hBridge3 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge10 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4825223779547164671441 : Int) * (4825223779547164671441 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23282784522707424808631059968751137481016481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P06AtanP1 * (q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (23282784522707424808631059968751137481016481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23282784522707424808631059968751137481016481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23282784522707424808631059968751137481016481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P06AtanP1 * (q11EdgeS001G010082P06AtanDown ^ 2)) = q11EdgeS001G010082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06AtanDown ^ 2) 1 q11EdgeS001G010082P06AtanP1 q11EdgeS001G010082P06AtanP2 q11EdgeS001G010082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_88506259776aa4b1 : q11EdgeS001G010082P06AtanP3 = N3.frac (112344645533040548790059923098378811735488169078997102201071019121) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanP3_exact : (q11EdgeS001G010082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P06AtanP3 = N3.frac (112344645533040548790059923098378811735488169078997102201071019121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88506259776aa4b1
  have hBridge2 : q11EdgeS001G010082P06AtanP2 = N3.frac (23282784522707424808631059968751137481016481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a39b9293c884a3d0
  have hBridge3 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge10 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23282784522707424808631059968751137481016481 : Int) * (4825223779547164671441 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (112344645533040548790059923098378811735488169078997102201071019121 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P06AtanP2 * (q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (112344645533040548790059923098378811735488169078997102201071019121) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (112344645533040548790059923098378811735488169078997102201071019121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (112344645533040548790059923098378811735488169078997102201071019121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P06AtanP2 * (q11EdgeS001G010082P06AtanDown ^ 2)) = q11EdgeS001G010082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06AtanDown ^ 2) 2 q11EdgeS001G010082P06AtanP2 q11EdgeS001G010082P06AtanP3 q11EdgeS001G010082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e988c4920974bc15 : q11EdgeS001G010082P06AtanP4 = N3.frac (542088055130824407254248559957652266644667940856153726046553225730053000354648993623361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanP4_exact : (q11EdgeS001G010082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P06AtanP4 = N3.frac (542088055130824407254248559957652266644667940856153726046553225730053000354648993623361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e988c4920974bc15
  have hBridge2 : q11EdgeS001G010082P06AtanP3 = N3.frac (112344645533040548790059923098378811735488169078997102201071019121) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_88506259776aa4b1
  have hBridge3 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge10 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (112344645533040548790059923098378811735488169078997102201071019121 : Int) * (4825223779547164671441 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (542088055130824407254248559957652266644667940856153726046553225730053000354648993623361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P06AtanP3 * (q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (542088055130824407254248559957652266644667940856153726046553225730053000354648993623361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (542088055130824407254248559957652266644667940856153726046553225730053000354648993623361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (542088055130824407254248559957652266644667940856153726046553225730053000354648993623361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P06AtanP3 * (q11EdgeS001G010082P06AtanDown ^ 2)) = q11EdgeS001G010082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06AtanDown ^ 2) 3 q11EdgeS001G010082P06AtanP3 q11EdgeS001G010082P06AtanP4 q11EdgeS001G010082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_791910253f8ac42d : q11EdgeS001G010082P06AtanP5 = N3.frac (2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanP5_exact : (q11EdgeS001G010082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P06AtanP5 = N3.frac (2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_791910253f8ac42d
  have hBridge2 : q11EdgeS001G010082P06AtanP4 = N3.frac (542088055130824407254248559957652266644667940856153726046553225730053000354648993623361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e988c4920974bc15
  have hBridge3 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge10 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (542088055130824407254248559957652266644667940856153726046553225730053000354648993623361 : Int) * (4825223779547164671441 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P06AtanP4 * (q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P06AtanP4 * (q11EdgeS001G010082P06AtanDown ^ 2)) = q11EdgeS001G010082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06AtanDown ^ 2) 4 q11EdgeS001G010082P06AtanP4 q11EdgeS001G010082P06AtanP5 q11EdgeS001G010082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7e0436acb2763028 : q11EdgeS001G010082P06AtanP6 = N3.frac (12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanP6_exact : (q11EdgeS001G010082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P06AtanP6 = N3.frac (12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7e0436acb2763028
  have hBridge2 : q11EdgeS001G010082P06AtanP5 = N3.frac (2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_791910253f8ac42d
  have hBridge3 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69463830729 : Int) * (69463830729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4825223779547164671441 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P06AtanDown ^ 2) = (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanDown) := pow_two q11EdgeS001G010082P06AtanDown
  have hBridge10 : (q11EdgeS001G010082P06AtanDown ^ 2) = N3.frac (4825223779547164671441) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2615696174225728318334528481350905440287676483130437234752383659537056591868650914528428640174026625667133201 : Int) * (4825223779547164671441 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P06AtanP5 * (q11EdgeS001G010082P06AtanDown ^ 2)) = N3.frac (12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P06AtanP5 * (q11EdgeS001G010082P06AtanDown ^ 2)) = q11EdgeS001G010082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P06AtanDown ^ 2) 5 q11EdgeS001G010082P06AtanP5 q11EdgeS001G010082P06AtanP6 q11EdgeS001G010082P06AtanP5_exact hBridge19
def q11EdgeS001G010082P06AtanSeries : QI := ⟨((1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Rat) / (5005 * 2 ^ 520)), ((1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G010082P06AtanShifted : QI := ⟨((1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Rat) / (5005 * 2 ^ 520)), ((1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G010082P06AtanPositive : QI := ⟨((494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923 : Rat) / (95462799072265625 * 2 ^ 520)), ((494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G010082P06AtanValue : QI := ⟨((828868596241 : Rat) / 549755813888), ((414434298121 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_85d7c3fc9a395f44 : q11EdgeS001G010082P06AtanSeries.lo = N3.frac (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b5065ee9f28d4d4 : q11EdgeS001G010082P06AtanSeries.hi = N3.frac (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanSeries_exact : atser q11EdgeS001G010082P06AtanRatio = q11EdgeS001G010082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P06AtanRatio q11EdgeS001G010082P06AtanDown q11EdgeS001G010082P06AtanUp q11EdgeS001G010082P06AtanH0 q11EdgeS001G010082P06AtanP6 q11EdgeS001G010082P06AtanSeries
    q11EdgeS001G010082P06AtanDown_exact q11EdgeS001G010082P06AtanUp_exact q11EdgeS001G010082P06AtanH0_exact q11EdgeS001G010082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P06AtanDown = N3.frac (69463830729) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082P06AtanUp = N3.frac (34731915365) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082P06AtanH0 = N3.frac (992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b1d7fa1250b86c70
  have hBridge7 : q11EdgeS001G010082P06AtanP6 = N3.frac (12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7e0436acb2763028
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (69463830729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69463830729 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (69463830729 : Int) * (992846679304438510229879705198395076653243410434494765722979883329149075945013613029463987054278357179473878147945648738477 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (68966933671053264132997298719933736967107880091256416748817585921048180403051191327079395286339839138363175344946068563061658717259733 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanH0) = N3.frac (68966933671053264132997298719933736967107880091256416748817585921048180403051191327079395286339839138363175344946068563061658717259733) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69463830729 : Int) * (12621319379944527732981149832837588706480586038122944051207574879629206190815483213686704055948219802703018551920729414357547612641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (876725192985113911853648702536016907655489493876892926464220489481155729123445600427874146580304885963848257347968245865143989648052484645289 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanP6) = N3.frac (876725192985113911853648702536016907655489493876892926464220489481155729123445600427874146580304885963848257347968245865143989648052484645289) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (876725192985113911853648702536016907655489493876892926464220489481155729123445600427874146580304885963848257347968245865143989648052484645289 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (876725192985113911853648702536016907655489493876892926464220489481155729123445600427874146580304885963848257347968245865143989648052484645289 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanP6) / (13 : Rat)) = N3.frac (876725192985113911853648702536016907655489493876892926464220489481155729123445600427874146580304885963848257347968245865143989648052484645289) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((68966933671053264132997298719933736967107880091256416748817585921048180403051191327079395286339839138363175344946068563061658717259733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (876725192985113911853648702536016907655489493876892926464220489481155729123445600427874146580304885963848257347968245865143989648052484645289 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanH0) - ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanP6) / (13 : Rat))) = N3.frac (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((68966933671053264132997298719933736967107880091256416748817585921048180403051191327079395286339839138363175344946068563061658717259733 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (876725192985113911853648702536016907655489493876892926464220489481155729123445600427874146580304885963848257347968245865143989648052484645289 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1083886788589616172504407029256091797522758782975068111901596722977487145193159239286414713687866907156412044532872612340665746629286574652760694366618554179369 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanH0) + ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanP6) / (13 : Rat))) = N3.frac (1083886788589616172504407029256091797522758782975068111901596722977487145193159239286414713687866907156412044532872612340665746629286574652760694366618554179369) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34731915365 : Int) * 1099511627776 - (69463830729 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G010082P06AtanUp - q11EdgeS001G010082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1083886788589616172504407029256091797522758782975068111901596722977487145193159239286414713687866907156412044532872612340665746629286574652760694366618554179369 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanH0) + ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P06AtanUp - q11EdgeS001G010082P06AtanDown)) = N3.frac (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P06AtanSeries.lo = N3.frac (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85d7c3fc9a395f44
  have hBridge52 : q11EdgeS001G010082P06AtanSeries.hi = N3.frac (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b5065ee9f28d4d4
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanH0) - ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanP6) / (13 : Rat))) = q11EdgeS001G010082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanH0) + ((q11EdgeS001G010082P06AtanDown * q11EdgeS001G010082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P06AtanUp - q11EdgeS001G010082P06AtanDown)) = q11EdgeS001G010082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a4c273f8d11cf61 : q11EdgeS001G010082P06AtanShifted.lo = N3.frac (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4f4811ba8c185708 : q11EdgeS001G010082P06AtanShifted.hi = N3.frac (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanShifted_exact : atanS q11EdgeS001G010082P06AtanReduced = q11EdgeS001G010082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P06AtanReduced q11EdgeS001G010082P06AtanRatio q11EdgeS001G010082P06AtanIndex q11EdgeS001G010082P06AtanSeries q11EdgeS001G010082P06AtanShifted
    q11EdgeS001G010082P06AtanIndex_exact q11EdgeS001G010082P06AtanRatio_exact q11EdgeS001G010082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P06AtanSeries.lo = N3.frac (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85d7c3fc9a395f44
  have hBridge5 : q11EdgeS001G010082P06AtanSeries.hi = N3.frac (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b5065ee9f28d4d4
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P06AtanSeries.lo) = N3.frac (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P06AtanSeries.hi) = N3.frac (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P06AtanShifted.lo = N3.frac (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a4c273f8d11cf61
  have hBridge17 : q11EdgeS001G010082P06AtanShifted.hi = N3.frac (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f4811ba8c185708
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P06AtanSeries.lo) = q11EdgeS001G010082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P06AtanSeries.hi) = q11EdgeS001G010082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_91bb3a97fa6b97b2 : q11EdgeS001G010082P06AtanPositive.lo = N3.frac (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7cd0751cee87d73b : q11EdgeS001G010082P06AtanPositive.hi = N3.frac (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P06AtanPositive_exact : atanP q11EdgeS001G010082P06AtanMagnitude = q11EdgeS001G010082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P06AtanMagnitude q11EdgeS001G010082P06AtanReduced q11EdgeS001G010082P06AtanShifted q11EdgeS001G010082P06AtanPositive
    q11EdgeS001G010082P06AtanReduced_exact q11EdgeS001G010082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P06AtanMagnitude = N3.frac (438960215382893410449) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (438960215382893410449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 411228031995393410448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P06AtanShifted.lo = N3.frac (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a4c273f8d11cf61
  have hBridge24 : q11EdgeS001G010082P06AtanShifted.hi = N3.frac (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4f4811ba8c185708
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1083886788605240523998738570374156691657873580335339845605634903587537225776084224839207640616569039202244821848527546130928386776878291771035532234576536510249 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P06AtanShifted.hi) = N3.frac (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1083886788589615497426008430718379670213257830242049217174686437769933767743382338796503288634754577693319177698110420177507588693737258491888665366205377306839 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P06AtanShifted.lo) = N3.frac (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P06AtanPositive.lo = N3.frac (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91bb3a97fa6b97b2
  have hBridge46 : q11EdgeS001G010082P06AtanPositive.hi = N3.frac (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cd0751cee87d73b
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P06AtanShifted.hi) = q11EdgeS001G010082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P06AtanShifted.lo) = q11EdgeS001G010082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P06AtanValue_exact : atanI q11EdgeS001G010082P06AtanArgument = q11EdgeS001G010082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P06AtanArgument q11EdgeS001G010082P06AtanMagnitude q11EdgeS001G010082P06AtanPositive q11EdgeS001G010082P06AtanValue
    q11EdgeS001G010082P06AtanMagnitude_exact q11EdgeS001G010082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P06AtanArgument = N3.frac (438960215382893410449) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (438960215382893410449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438960215382893410449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P06AtanPositive.lo = N3.frac (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91bb3a97fa6b97b2
  have hBridge10 : q11EdgeS001G010082P06AtanPositive.hi = N3.frac (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7cd0751cee87d73b
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1657737192482 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 206878869945879409932700985014512519687579398435166735482030484742301230610912102163609627152122319200859056863417901663678752189542815828961933218708617208901416527748661248 rfl
  have hInt13 : (494023677455424786827182151764675713218713351779507063999571648232020965191902625141788794489128217574023634589170880101658820294925129764973688460352776014772515682497124923 : Int) * 1099511627776 < ((1657737192482 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 120787529904524391255619303637930155449306470373744049945246981204121762409195820780205709089700686929944700217750861444343895190700312015676252392987920391098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P06AtanPositive.lo) = N3.frac (1657737192482) 1099511627776 := root129_rdn_cert (1657737192482 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1657737192484 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 206893029167382270473397448805597558424606945869887046086027710891389026046879118194319650009707528599408964259760806589871713450926379180326797859987972287319828135344603135 rfl
  have hInt17 : (494023677455722810559532041908607317136852366669067697869925962559464022575778474104110332671655333068963613601740185065201266778144790285819795099131798493050005011434513861 : Int) * 1099511627776 ≤ (1657737192484 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 120773370683021530714922839846845116712278922939023739341249755055033966973228804749495686232115477531394792821407956518150933929316748664311387751708565312680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G010082P06AtanPositive.hi) = N3.frac (1657737192484) 1099511627776 := root129_rup_cert (1657737192484 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P06AtanValue.lo = N3.frac (828868596241) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G010082P06AtanValue.hi = N3.frac (414434298121) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657737192482 : Int) * 549755813888 = (828868596241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P06AtanPositive.lo) = q11EdgeS001G010082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657737192484 : Int) * 274877906944 = (414434298121 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P06AtanPositive.hi) = q11EdgeS001G010082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P06 : EV := ⟨⟨((-870463632875 : Rat) / 1099511627776), ((-870463632873 : Rat) / 1099511627776)⟩, ⟨((748317468023 : Rat) / 2199023255552), ((748317468025 : Rat) / 2199023255552)⟩, ⟨((828868596241 : Rat) / 549755813888), ((414434298121 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G010082P06AtU_exact : edge q11EdgeS001G010082P06U q11EdgeS001G010082Y = q11EdgeS001G010082P06 := by
  refine q11Edge082_exact q11EdgeS001G010082P06U q11EdgeS001G010082Y q11EdgeS001G010082P06LogArgument q11EdgeS001G010082P06AtanArgument q11EdgeS001G010082P06LogValue q11EdgeS001G010082P06AtanValue q11EdgeS001G010082P06
    q11EdgeS001G010082P06LogArgument_exact q11EdgeS001G010082P06AtanArgument_exact q11EdgeS001G010082P06LogValue_exact q11EdgeS001G010082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P06U = N3.frac (438960215382893410449) (312969296311169005000) := rfl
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
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (438960215382893410449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438960215382893410449 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P06LogValue.lo = N3.frac (748317468023) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082P06LogValue.hi = N3.frac (748317468025) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (748317468023 : Int) * (2199023255552 : Int) = (748317468023 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.lo) = N3.frac (748317468023) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (748317468025 : Int) * (2199023255552 : Int) = (748317468025 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.hi) = N3.frac (748317468025) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P06AtanValue.lo = N3.frac (828868596241) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G010082P06AtanValue.hi = N3.frac (414434298121) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((748317468023 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450705787529 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1450705787529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (438960215382893410449 : Int) * (-1450705787529 : Int) * (688226760862005409793976565760000 : Int) = (-636802124950939845280081182490521 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.lo) - (1 : Rat))) = N3.frac (-636802124950939845280081182490521) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (828868596241 : Int) * (1075354313846883452803088384 : Int) = (143664599469344407164921875 : Int) * 62593859262233801 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P06AtanValue.lo) = N3.frac (143664599469344407164921875) (1075354313846883452803088384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075354313846883452803088384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-636802124950939845280081182490521 : Int) * 1075354313846883452803088384 + (143664599469344407164921875 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (-544856781290559424694531182490521 : Int) * 688226760862005409793976565760000 * 1075354313846883452803088384 := rfl
  have hBridge57 : ((q11EdgeS001G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P06AtanValue.lo)) = N3.frac (-544856781290559424694531182490521) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((748317468025 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1450705787527 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1450705787527) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (438960215382893410449 : Int) * (-1450705787527 : Int) * (688226760862005409793976565760000 : Int) = (-636802124950061924849315395669623 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.hi) - (1 : Rat))) = N3.frac (-636802124950061924849315395669623) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (414434298121 : Int) * (537677156923441726401544192 : Int) = (71832299734758866655546875 : Int) * 62593859262233801 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P06AtanValue.hi) = N3.frac (71832299734758866655546875) (537677156923441726401544192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537677156923441726401544192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688226760862005409793976565760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-636802124950061924849315395669623 : Int) * 537677156923441726401544192 + (71832299734758866655546875 : Int) * 688226760862005409793976565760000) * (688226760862005409793976565760000 : Int) = (-544856781289570575530215395669623 : Int) * 688226760862005409793976565760000 * 537677156923441726401544192 := rfl
  have hBridge77 : ((q11EdgeS001G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P06AtanValue.hi)) = N3.frac (-544856781289570575530215395669623) (688226760862005409793976565760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-870463632875 : Int) * 688226760862005409793976565760000 ≤ (-544856781290559424694531182490521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160080499625874698723080959688704 rfl
  have hInt80 : (-544856781290559424694531182490521 : Int) * 1099511627776 < ((-870463632875 : Int)+1) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 528146261236130711070895606071295 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P06AtanValue.lo))) = N3.frac (-870463632875) 1099511627776 := root129_rdn_cert (-870463632875 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688226760862005409793976565760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-870463632873 : Int)-1) * 688226760862005409793976565760000 < (-544856781289570575530215395669623 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 559104893045657349668872547991551 rfl
  have hInt84 : (-544856781289570575530215395669623 : Int) * 1099511627776 ≤ (-870463632873 : Int) * 688226760862005409793976565760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129121867816348060125104017768448 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P06AtanValue.hi))) = N3.frac (-870463632873) 1099511627776 := root129_rup_cert (-870463632873 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P06.g.lo = N3.frac (-870463632875) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-870463632875 : Int) * 1099511627776 = (-870463632875 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P06AtanValue.lo))) = q11EdgeS001G010082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P06.g.hi = N3.frac (-870463632873) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-870463632873 : Int) * 1099511627776 = (-870463632873 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P06AtanValue.hi))) = q11EdgeS001G010082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P06.l.lo = N3.frac (748317468023) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (748317468023 : Int) * 2199023255552 = (748317468023 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.lo) = q11EdgeS001G010082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P06.l.hi = N3.frac (748317468025) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (748317468025 : Int) * 2199023255552 = (748317468025 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P06LogValue.hi) = q11EdgeS001G010082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P06.a.lo = N3.frac (828868596241) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (828868596241 : Int) * 549755813888 = (828868596241 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G010082P06AtanValue.lo = q11EdgeS001G010082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P06.a.hi = N3.frac (414434298121) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (414434298121 : Int) * 274877906944 = (414434298121 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G010082P06AtanValue.hi = q11EdgeS001G010082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P06_exact : edge (q11EdgeS001G010082X - pinnedEdge 6) q11EdgeS001G010082Y = q11EdgeS001G010082P06 := by
  rw [q11EdgeS001G010082P06U_exact]
  exact q11EdgeS001G010082P06AtU_exact

end Li2Lean.P0.Q11Data
end
