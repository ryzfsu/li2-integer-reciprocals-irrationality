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
def q11EdgeS001G010082P08U : Rat := ((360717891305101159199 : Rat) / 312969296311169005000)
def q11EdgeS001G010082P08LogArgument : Rat := ((130886471103036705444080025962573542321601 : Rat) / 97949780433508304960567109672690025000000)
def q11EdgeS001G010082P08AtanArgument : Rat := ((360717891305101159199 : Rat) / 27732183387500000000)
theorem q11EdgeS001G010082P08U_exact : q11EdgeS001G010082X - pinnedEdge 8 = q11EdgeS001G010082P08U := by
  have hBridge1 : q11EdgeS001G010082X = N3.frac (751929511694062415449) (312969296311169005000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751929511694062415449 : Int) * 32 - (40 : Int) * 312969296311169005000) * (312969296311169005000 : Int) = (360717891305101159199 : Int) * 312969296311169005000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G010082X - pinnedEdge 8) = N3.frac (360717891305101159199) (312969296311169005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G010082P08U = N3.frac (360717891305101159199) (312969296311169005000) := rfl
  have hInt9 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (360717891305101159199 : Int) * 312969296311169005000 = (360717891305101159199 : Int) * 312969296311169005000 := rfl
  have hBridge12 : (q11EdgeS001G010082X - pinnedEdge 8) = q11EdgeS001G010082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G010082P08LogArgument_exact : q11EdgeS001G010082P08U ^ 2 + q11EdgeS001G010082Y ^ 2 = q11EdgeS001G010082P08LogArgument := by
  have hBridge1 : q11EdgeS001G010082P08U = N3.frac (360717891305101159199) (312969296311169005000) := rfl
  have hInt2 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (360717891305101159199 : Int) * (360717891305101159199 : Int) * (97949780433508304960567109672690025000000 : Int) = (130117397107598774468923775962573542321601 : Int) * 312969296311169005000 * 312969296311169005000 := rfl
  have hBridge6 : (q11EdgeS001G010082P08U * q11EdgeS001G010082P08U) = N3.frac (130117397107598774468923775962573542321601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08U ^ 2) = (q11EdgeS001G010082P08U * q11EdgeS001G010082P08U) := pow_two q11EdgeS001G010082P08U
  have hBridge8 : (q11EdgeS001G010082P08U ^ 2) = N3.frac (130117397107598774468923775962573542321601) (97949780433508304960567109672690025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((130117397107598774468923775962573542321601 : Int) * 3917991217340332198422684386907601 + (30762959817517239006250000000000 : Int) * 97949780433508304960567109672690025000000) * (97949780433508304960567109672690025000000 : Int) = (130886471103036705444080025962573542321601 : Int) * 97949780433508304960567109672690025000000 * 3917991217340332198422684386907601 := rfl
  have hBridge21 : ((q11EdgeS001G010082P08U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = N3.frac (130886471103036705444080025962573542321601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G010082P08LogArgument = N3.frac (130886471103036705444080025962573542321601) (97949780433508304960567109672690025000000) := rfl
  have hInt23 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (130886471103036705444080025962573542321601 : Int) * 97949780433508304960567109672690025000000 = (130886471103036705444080025962573542321601 : Int) * 97949780433508304960567109672690025000000 := rfl
  have hBridge26 : ((q11EdgeS001G010082P08U ^ 2) + (q11EdgeS001G010082Y ^ 2)) = q11EdgeS001G010082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G010082P08AtanArgument_exact : q11EdgeS001G010082P08U / q11EdgeS001G010082Y = q11EdgeS001G010082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G010082P08U = N3.frac (360717891305101159199) (312969296311169005000) := rfl
  have hBridge2 : q11EdgeS001G010082Y = N3.frac (5546436677500000) (62593859262233801) := rfl
  have hInt3 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5546436677500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (360717891305101159199 : Int) * 62593859262233801 * (27732183387500000000 : Int) = (360717891305101159199 : Int) * 312969296311169005000 * (5546436677500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G010082P08U / q11EdgeS001G010082Y) = N3.frac (360717891305101159199) (27732183387500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G010082P08AtanArgument = N3.frac (360717891305101159199) (27732183387500000000) := rfl
  have hInt10 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (360717891305101159199 : Int) * 27732183387500000000 = (360717891305101159199 : Int) * 27732183387500000000 := rfl
  have hBridge13 : (q11EdgeS001G010082P08U / q11EdgeS001G010082Y) = q11EdgeS001G010082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G010082P08LogK : Int := 1
def q11EdgeS001G010082P08LogDown : Rat := ((367308625551 : Rat) / 549755813888)
def q11EdgeS001G010082P08LogUp : Rat := ((734617251103 : Rat) / 1099511627776)
def q11EdgeS001G010082P08LogY : Rat := ((-182447188337 : Rat) / 917064439439)
theorem q11EdgeS001G010082P08LogK_exact : logRed q11EdgeS001G010082P08LogArgument = q11EdgeS001G010082P08LogK := by
  have hBridge1 : q11EdgeS001G010082P08LogArgument = N3.frac (130886471103036705444080025962573542321601) (97949780433508304960567109672690025000000) := rfl
  have hInt2 : (97949780433508304960567109672690025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-44321224398581489233562748378449811761599 : Int) * 130886471103036705444080025962573542321601 + (59224723432985066508484260505164486773040 : Int) * 97949780433508304960567109672690025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G010082P08LogArgument.num = (130886471103036705444080025962573542321601 : Int) ∧ q11EdgeS001G010082P08LogArgument.den = (97949780433508304960567109672690025000000 : Nat) := N3.canonical hInt2 (-44321224398581489233562748378449811761599) (59224723432985066508484260505164486773040) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 130886471103036705444080025962573542321601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (130886471103036705444080025962573542321601 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 130886471103036705444080025962573542321601 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97949780433508304960567109672690025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97949780433508304960567109672690025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97949780433508304960567109672690025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (130886471103036705444080025962573542321601 : Int) * 1 * (97949780433508304960567109672690025000000 : Int) = (130886471103036705444080025962573542321601 : Int) * 97949780433508304960567109672690025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G010082P08LogArgument / pow2z (0 : Int)) = N3.frac (130886471103036705444080025962573542321601) (97949780433508304960567109672690025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt41 : (4 : Int) * 97949780433508304960567109672690025000000 < (130886471103036705444080025962573542321601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 860291575076896489971639196960526964802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G010082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G010082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G010082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 130886471103036705444080025962573542321601 : Int) - (Nat.log2 97949780433508304960567109672690025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G010082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G010082P08LogDown_exact : rdn (q11EdgeS001G010082P08LogArgument / pow2z q11EdgeS001G010082P08LogK) = q11EdgeS001G010082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogArgument = N3.frac (130886471103036705444080025962573542321601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195899560867016609921134219345380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130886471103036705444080025962573542321601 : Int) * 1 * (195899560867016609921134219345380050000000 : Int) = (130886471103036705444080025962573542321601 : Int) * 97949780433508304960567109672690025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P08LogArgument / pow2z q11EdgeS001G010082P08LogK) = N3.frac (130886471103036705444080025962573542321601) (195899560867016609921134219345380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195899560867016609921134219345380050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734617251102 : Int) * 195899560867016609921134219345380050000000 ≤ (130886471103036705444080025962573542321601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139600459458029059427774517662626496389376 rfl
  have hInt18 : (130886471103036705444080025962573542321601 : Int) * 1099511627776 < ((734617251102 : Int)+1) * 195899560867016609921134219345380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56299101408987550493359701682753553610623 rfl
  have hBridge19 : (rdn (q11EdgeS001G010082P08LogArgument / pow2z q11EdgeS001G010082P08LogK)) = N3.frac (734617251102) 1099511627776 := root129_rdn_cert (734617251102 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P08LogDown = N3.frac (367308625551) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734617251102 : Int) * 549755813888 = (367308625551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G010082P08LogArgument / pow2z q11EdgeS001G010082P08LogK)) = q11EdgeS001G010082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P08LogUp_exact : rup (q11EdgeS001G010082P08LogArgument / pow2z q11EdgeS001G010082P08LogK) = q11EdgeS001G010082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G010082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G010082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G010082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogArgument = N3.frac (130886471103036705444080025962573542321601) (97949780433508304960567109672690025000000) := rfl
  have hInt10 : (97949780433508304960567109672690025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (195899560867016609921134219345380050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130886471103036705444080025962573542321601 : Int) * 1 * (195899560867016609921134219345380050000000 : Int) = (130886471103036705444080025962573542321601 : Int) * 97949780433508304960567109672690025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P08LogArgument / pow2z q11EdgeS001G010082P08LogK) = N3.frac (130886471103036705444080025962573542321601) (195899560867016609921134219345380050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (195899560867016609921134219345380050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734617251103 : Int)-1) * 195899560867016609921134219345380050000000 < (130886471103036705444080025962573542321601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139600459458029059427774517662626496389375 rfl
  have hInt18 : (130886471103036705444080025962573542321601 : Int) * 1099511627776 ≤ (734617251103 : Int) * 195899560867016609921134219345380050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56299101408987550493359701682753553610624 rfl
  have hBridge19 : (rup (q11EdgeS001G010082P08LogArgument / pow2z q11EdgeS001G010082P08LogK)) = N3.frac (734617251103) 1099511627776 := root129_rup_cert (734617251103 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G010082P08LogUp = N3.frac (734617251103) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734617251103 : Int) * 1099511627776 = (734617251103 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G010082P08LogArgument / pow2z q11EdgeS001G010082P08LogK)) = q11EdgeS001G010082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G010082P08LogY_exact : logCoordinate q11EdgeS001G010082P08LogDown = q11EdgeS001G010082P08LogY := by
  have hBridge1 : q11EdgeS001G010082P08LogDown = N3.frac (367308625551) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((367308625551 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182447188337 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G010082P08LogDown - (1 : Rat)) = N3.frac (-182447188337) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((367308625551 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (917064439439 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G010082P08LogDown + (1 : Rat)) = N3.frac (917064439439) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182447188337 : Int) * 549755813888 * (917064439439 : Int) = (-182447188337 : Int) * 549755813888 * (917064439439 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G010082P08LogDown - (1 : Rat)) / (q11EdgeS001G010082P08LogDown + (1 : Rat))) = N3.frac (-182447188337) (917064439439) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G010082P08LogDown = ((q11EdgeS001G010082P08LogDown - (1 : Rat)) / (q11EdgeS001G010082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G010082P08LogDown = N3.frac (-182447188337) (917064439439) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt23 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182447188337 : Int) * 917064439439 = (-182447188337 : Int) * 917064439439 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G010082P08LogDown = q11EdgeS001G010082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G010082P08LogH0 : Rat := ((1477516280622384290004385795904071425924100971263299414615970068226589533847886783657001889563737507483048199922254607287788 : Rat) / 1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465)
def q11EdgeS001G010082P08LogH1 : Rat := ((591926275635735083164124839514084175248960349368685699453645430928295526353541746378686393765728867 : Rat) / 1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665)
def q11EdgeS001G010082P08LogH2 : Rat := ((424247616470442091560144083010029785485133326870448935321041906845551838048 : Rat) / 2061115641139408853932618956783219684691101504917311805661782304562552205865)
def q11EdgeS001G010082P08LogH3 : Rat := ((72247404212112875932506450799010850625166193539375 : Rat) / 490154109321630595384481534172642433121236616253813)
def q11EdgeS001G010082P08LogH4 : Rat := ((9550661835707931024412052 : Rat) / 83259711422273162564837379)
def q11EdgeS001G010082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P08LogP1 : Rat := ((33286976532076748825569 : Rat) / 841007186083567298634721)
def q11EdgeS001G010082P08LogP2 : Rat := ((1108022806647028219735153619475642220788173761 : Rat) / 707293087044199993339800193611316642310586747841)
def q11EdgeS001G010082P08LogP3 : Rat := ((36882729161865441406979624369489234657522857591592700185681051695009 : Rat) / 594838568871402266647220478148115349117201011520147707261697634794387361)
def q11EdgeS001G010082P08LogP4 : Rat := ((1227714540049957683602904497718556920001475488781277782834204785796287953476796717528885121 : Rat) / 500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281)
def q11EdgeS001G010082P08LogP5 : Rat := ((40866905082732341170765782489399522345752483083943213967686270456630801485648344455827718713213476540870668458849 : Rat) / 420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601)
def q11EdgeS001G010082P08LogP6 : Rat := ((1360335710427519445958437510159688539377505212828010824395285671941981610814919292068444274287348181731130098083354627164604631955510081 : Rat) / 353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321)
theorem q11EdgeS001G010082P08LogH6_exact : hsum (q11EdgeS001G010082P08LogY ^ 2) 6 0 = q11EdgeS001G010082P08LogH6 := by
  have hBridge1 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt2 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge6 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge8 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G010082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G010082P08LogH5_exact : hsum (q11EdgeS001G010082P08LogY ^ 2) 5 1 = q11EdgeS001G010082P08LogH5 := by
  have hBridge1 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt2 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge6 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge8 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33286976532076748825569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 841007186083567298634721 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH6)) = q11EdgeS001G010082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 5 0 q11EdgeS001G010082P08LogH6 q11EdgeS001G010082P08LogH5 q11EdgeS001G010082P08LogH6_exact hBridge32
theorem q11EdgeS001G010082P08LogH4_exact : hsum (q11EdgeS001G010082P08LogY ^ 2) 4 2 = q11EdgeS001G010082P08LogH4 := by
  have hBridge1 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt2 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge6 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge8 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogH4 = N3.frac (9550661835707931024412052) (83259711422273162564837379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9251079046919240284981931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33286976532076748825569 : Int) * (1 : Int) * (9251079046919240284981931 : Int) = (33286976532076748825569 : Int) * 841007186083567298634721 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH5) = N3.frac (33286976532076748825569) (9251079046919240284981931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9251079046919240284981931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83259711422273162564837379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9251079046919240284981931 + (33286976532076748825569 : Int) * 9) * (83259711422273162564837379 : Int) = (9550661835707931024412052 : Int) * 9 * 9251079046919240284981931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH5)) = N3.frac (9550661835707931024412052) (83259711422273162564837379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83259711422273162564837379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83259711422273162564837379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9550661835707931024412052 : Int) * 83259711422273162564837379 = (9550661835707931024412052 : Int) * 83259711422273162564837379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH5)) = q11EdgeS001G010082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 4 1 q11EdgeS001G010082P08LogH5 q11EdgeS001G010082P08LogH4 q11EdgeS001G010082P08LogH5_exact hBridge32
theorem q11EdgeS001G010082P08LogH3_exact : hsum (q11EdgeS001G010082P08LogY ^ 2) 3 3 = q11EdgeS001G010082P08LogH3 := by
  have hBridge1 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt2 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge6 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge8 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogH3 = N3.frac (72247404212112875932506450799010850625166193539375) (490154109321630595384481534172642433121236616253813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P08LogH4 = N3.frac (9550661835707931024412052) (83259711422273162564837379) := rfl
  have hInt19 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83259711422273162564837379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70022015617375799340640219167520347588748088036259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33286976532076748825569 : Int) * (9550661835707931024412052 : Int) * (70022015617375799340640219167520347588748088036259 : Int) = (317912656391010941695175947355786148059729357588 : Int) * 841007186083567298634721 * 83259711422273162564837379 := rfl
  have hBridge23 : ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH4) = N3.frac (317912656391010941695175947355786148059729357588) (70022015617375799340640219167520347588748088036259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70022015617375799340640219167520347588748088036259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (490154109321630595384481534172642433121236616253813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70022015617375799340640219167520347588748088036259 + (317912656391010941695175947355786148059729357588 : Int) * 7) * (490154109321630595384481534172642433121236616253813 : Int) = (72247404212112875932506450799010850625166193539375 : Int) * 7 * 70022015617375799340640219167520347588748088036259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH4)) = N3.frac (72247404212112875932506450799010850625166193539375) (490154109321630595384481534172642433121236616253813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (490154109321630595384481534172642433121236616253813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (490154109321630595384481534172642433121236616253813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (72247404212112875932506450799010850625166193539375 : Int) * 490154109321630595384481534172642433121236616253813 = (72247404212112875932506450799010850625166193539375 : Int) * 490154109321630595384481534172642433121236616253813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH4)) = q11EdgeS001G010082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 3 2 q11EdgeS001G010082P08LogH4 q11EdgeS001G010082P08LogH3 q11EdgeS001G010082P08LogH4_exact hBridge32
theorem q11EdgeS001G010082P08LogH2_exact : hsum (q11EdgeS001G010082P08LogY ^ 2) 2 4 = q11EdgeS001G010082P08LogH2 := by
  have hBridge1 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt2 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge6 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge8 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogH2 = N3.frac (424247616470442091560144083010029785485133326870448935321041906845551838048) (2061115641139408853932618956783219684691101504917311805661782304562552205865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P08LogH3 = N3.frac (72247404212112875932506450799010850625166193539375) (490154109321630595384481534172642433121236616253813) := rfl
  have hInt19 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (490154109321630595384481534172642433121236616253813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (412223128227881770786523791356643936938220300983462361132356460912510441173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33286976532076748825569 : Int) * (72247404212112875932506450799010850625166193539375 : Int) * (412223128227881770786523791356643936938220300983462361132356460912510441173 : Int) = (2404897648512064154724058330677169709382605177397314837737089186608279375 : Int) * 841007186083567298634721 * 490154109321630595384481534172642433121236616253813 := rfl
  have hBridge23 : ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH3) = N3.frac (2404897648512064154724058330677169709382605177397314837737089186608279375) (412223128227881770786523791356643936938220300983462361132356460912510441173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (412223128227881770786523791356643936938220300983462361132356460912510441173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2061115641139408853932618956783219684691101504917311805661782304562552205865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 412223128227881770786523791356643936938220300983462361132356460912510441173 + (2404897648512064154724058330677169709382605177397314837737089186608279375 : Int) * 5) * (2061115641139408853932618956783219684691101504917311805661782304562552205865 : Int) = (424247616470442091560144083010029785485133326870448935321041906845551838048 : Int) * 5 * 412223128227881770786523791356643936938220300983462361132356460912510441173 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH3)) = N3.frac (424247616470442091560144083010029785485133326870448935321041906845551838048) (2061115641139408853932618956783219684691101504917311805661782304562552205865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2061115641139408853932618956783219684691101504917311805661782304562552205865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2061115641139408853932618956783219684691101504917311805661782304562552205865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (424247616470442091560144083010029785485133326870448935321041906845551838048 : Int) * 2061115641139408853932618956783219684691101504917311805661782304562552205865 = (424247616470442091560144083010029785485133326870448935321041906845551838048 : Int) * 2061115641139408853932618956783219684691101504917311805661782304562552205865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH3)) = q11EdgeS001G010082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 2 3 q11EdgeS001G010082P08LogH3 q11EdgeS001G010082P08LogH2 q11EdgeS001G010082P08LogH3_exact hBridge32
theorem q11EdgeS001G010082P08LogH1_exact : hsum (q11EdgeS001G010082P08LogY ^ 2) 1 5 = q11EdgeS001G010082P08LogH1 := by
  have hBridge1 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt2 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge6 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge8 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogH1 = N3.frac (591926275635735083164124839514084175248960349368685699453645430928295526353541746378686393765728867) (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P08LogH2 = N3.frac (424247616470442091560144083010029785485133326870448935321041906845551838048) (2061115641139408853932618956783219684691101504917311805661782304562552205865) := rfl
  have hInt19 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2061115641139408853932618956783219684691101504917311805661782304562552205865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33286976532076748825569 : Int) * (424247616470442091560144083010029785485133326870448935321041906845551838048 : Int) * (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 : Int) = (14121920453241103079742065329222986415364071518911411700082596584954090590017069094577893289449312 : Int) * 841007186083567298634721 * 2061115641139408853932618956783219684691101504917311805661782304562552205865 := rfl
  have hBridge23 : ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH2) = N3.frac (14121920453241103079742065329222986415364071518911411700082596584954090590017069094577893289449312) (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 + (14121920453241103079742065329222986415364071518911411700082596584954090590017069094577893289449312 : Int) * 3) * (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 : Int) = (591926275635735083164124839514084175248960349368685699453645430928295526353541746378686393765728867 : Int) * 3 * 1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH2)) = N3.frac (591926275635735083164124839514084175248960349368685699453645430928295526353541746378686393765728867) (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (591926275635735083164124839514084175248960349368685699453645430928295526353541746378686393765728867 : Int) * 1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 = (591926275635735083164124839514084175248960349368685699453645430928295526353541746378686393765728867 : Int) * 1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH2)) = q11EdgeS001G010082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 1 4 q11EdgeS001G010082P08LogH2 q11EdgeS001G010082P08LogH1 q11EdgeS001G010082P08LogH2_exact hBridge32
theorem q11EdgeS001G010082P08LogH0_exact : hsum (q11EdgeS001G010082P08LogY ^ 2) 0 6 = q11EdgeS001G010082P08LogH0 := by
  have hBridge1 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt2 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge6 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge8 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G010082P08LogH0 = N3.frac (1477516280622384290004385795904071425924100971263299414615970068226589533847886783657001889563737507483048199922254607287788) (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G010082P08LogH1 = N3.frac (591926275635735083164124839514084175248960349368685699453645430928295526353541746378686393765728867) (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665) := rfl
  have hInt19 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33286976532076748825569 : Int) * (591926275635735083164124839514084175248960349368685699453645430928295526353541746378686393765728867 : Int) * (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 : Int) = (19703436045806306740331766683704443350891124971918927578399795239177352752270421237888220992385705341158428817863531000323 : Int) * 841007186083567298634721 * 1733413065547481940253148322554583566500788833549322863260688503030024307290574031852325501428838665 := rfl
  have hBridge23 : ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH1) = N3.frac (19703436045806306740331766683704443350891124971918927578399795239177352752270421237888220992385705341158428817863531000323) (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 + (19703436045806306740331766683704443350891124971918927578399795239177352752270421237888220992385705341158428817863531000323 : Int) * 1) * (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 : Int) = (1477516280622384290004385795904071425924100971263299414615970068226589533847886783657001889563737507483048199922254607287788 : Int) * 1 * 1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH1)) = N3.frac (1477516280622384290004385795904071425924100971263299414615970068226589533847886783657001889563737507483048199922254607287788) (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1477516280622384290004385795904071425924100971263299414615970068226589533847886783657001889563737507483048199922254607287788 : Int) * 1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 = (1477516280622384290004385795904071425924100971263299414615970068226589533847886783657001889563737507483048199922254607287788 : Int) * 1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G010082P08LogY ^ 2) * q11EdgeS001G010082P08LogH1)) = q11EdgeS001G010082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 0 5 q11EdgeS001G010082P08LogH1 q11EdgeS001G010082P08LogH0 q11EdgeS001G010082P08LogH1_exact hBridge32
theorem q11EdgeS001G010082P08LogP0_exact : (q11EdgeS001G010082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P08LogP0 := by
  have hBridge1 : q11EdgeS001G010082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G010082P08LogP1_exact : (q11EdgeS001G010082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P08LogP1 := by
  have hBridge1 : q11EdgeS001G010082P08LogP1 = N3.frac (33286976532076748825569) (841007186083567298634721) := rfl
  have hBridge2 : q11EdgeS001G010082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt4 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge8 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge10 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33286976532076748825569 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 1 * 841007186083567298634721 := rfl
  have hBridge15 : (q11EdgeS001G010082P08LogP0 * (q11EdgeS001G010082P08LogY ^ 2)) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33286976532076748825569 : Int) * 841007186083567298634721 = (33286976532076748825569 : Int) * 841007186083567298634721 := rfl
  have hBridge19 : (q11EdgeS001G010082P08LogP0 * (q11EdgeS001G010082P08LogY ^ 2)) = q11EdgeS001G010082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 0 q11EdgeS001G010082P08LogP0 q11EdgeS001G010082P08LogP1 q11EdgeS001G010082P08LogP0_exact hBridge19
theorem q11EdgeS001G010082P08LogP2_exact : (q11EdgeS001G010082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P08LogP2 := by
  have hBridge1 : q11EdgeS001G010082P08LogP2 = N3.frac (1108022806647028219735153619475642220788173761) (707293087044199993339800193611316642310586747841) := rfl
  have hBridge2 : q11EdgeS001G010082P08LogP1 = N3.frac (33286976532076748825569) (841007186083567298634721) := rfl
  have hBridge3 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt4 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge8 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge10 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge9.trans hBridge8
  have hInt11 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (707293087044199993339800193611316642310586747841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33286976532076748825569 : Int) * (33286976532076748825569 : Int) * (707293087044199993339800193611316642310586747841 : Int) = (1108022806647028219735153619475642220788173761 : Int) * 841007186083567298634721 * 841007186083567298634721 := rfl
  have hBridge15 : (q11EdgeS001G010082P08LogP1 * (q11EdgeS001G010082P08LogY ^ 2)) = N3.frac (1108022806647028219735153619475642220788173761) (707293087044199993339800193611316642310586747841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (707293087044199993339800193611316642310586747841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (707293087044199993339800193611316642310586747841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1108022806647028219735153619475642220788173761 : Int) * 707293087044199993339800193611316642310586747841 = (1108022806647028219735153619475642220788173761 : Int) * 707293087044199993339800193611316642310586747841 := rfl
  have hBridge19 : (q11EdgeS001G010082P08LogP1 * (q11EdgeS001G010082P08LogY ^ 2)) = q11EdgeS001G010082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 1 q11EdgeS001G010082P08LogP1 q11EdgeS001G010082P08LogP2 q11EdgeS001G010082P08LogP1_exact hBridge19
theorem q11EdgeS001G010082P08LogP3_exact : (q11EdgeS001G010082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P08LogP3 := by
  have hBridge1 : q11EdgeS001G010082P08LogP3 = N3.frac (36882729161865441406979624369489234657522857591592700185681051695009) (594838568871402266647220478148115349117201011520147707261697634794387361) := rfl
  have hBridge2 : q11EdgeS001G010082P08LogP2 = N3.frac (1108022806647028219735153619475642220788173761) (707293087044199993339800193611316642310586747841) := rfl
  have hBridge3 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt4 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge8 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge10 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge9.trans hBridge8
  have hInt11 : (707293087044199993339800193611316642310586747841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (594838568871402266647220478148115349117201011520147707261697634794387361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1108022806647028219735153619475642220788173761 : Int) * (33286976532076748825569 : Int) * (594838568871402266647220478148115349117201011520147707261697634794387361 : Int) = (36882729161865441406979624369489234657522857591592700185681051695009 : Int) * 707293087044199993339800193611316642310586747841 * 841007186083567298634721 := rfl
  have hBridge15 : (q11EdgeS001G010082P08LogP2 * (q11EdgeS001G010082P08LogY ^ 2)) = N3.frac (36882729161865441406979624369489234657522857591592700185681051695009) (594838568871402266647220478148115349117201011520147707261697634794387361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (594838568871402266647220478148115349117201011520147707261697634794387361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594838568871402266647220478148115349117201011520147707261697634794387361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36882729161865441406979624369489234657522857591592700185681051695009 : Int) * 594838568871402266647220478148115349117201011520147707261697634794387361 = (36882729161865441406979624369489234657522857591592700185681051695009 : Int) * 594838568871402266647220478148115349117201011520147707261697634794387361 := rfl
  have hBridge19 : (q11EdgeS001G010082P08LogP2 * (q11EdgeS001G010082P08LogY ^ 2)) = q11EdgeS001G010082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 2 q11EdgeS001G010082P08LogP2 q11EdgeS001G010082P08LogP3 q11EdgeS001G010082P08LogP2_exact hBridge19
theorem q11EdgeS001G010082P08LogP4_exact : (q11EdgeS001G010082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P08LogP4 := by
  have hBridge1 : q11EdgeS001G010082P08LogP4 = N3.frac (1227714540049957683602904497718556920001475488781277782834204785796287953476796717528885121) (500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281) := rfl
  have hBridge2 : q11EdgeS001G010082P08LogP3 = N3.frac (36882729161865441406979624369489234657522857591592700185681051695009) (594838568871402266647220478148115349117201011520147707261697634794387361) := rfl
  have hBridge3 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt4 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge8 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge10 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge9.trans hBridge8
  have hInt11 : (594838568871402266647220478148115349117201011520147707261697634794387361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36882729161865441406979624369489234657522857591592700185681051695009 : Int) * (33286976532076748825569 : Int) * (500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281 : Int) = (1227714540049957683602904497718556920001475488781277782834204785796287953476796717528885121 : Int) * 594838568871402266647220478148115349117201011520147707261697634794387361 * 841007186083567298634721 := rfl
  have hBridge15 : (q11EdgeS001G010082P08LogP3 * (q11EdgeS001G010082P08LogY ^ 2)) = N3.frac (1227714540049957683602904497718556920001475488781277782834204785796287953476796717528885121) (500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1227714540049957683602904497718556920001475488781277782834204785796287953476796717528885121 : Int) * 500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281 = (1227714540049957683602904497718556920001475488781277782834204785796287953476796717528885121 : Int) * 500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281 := rfl
  have hBridge19 : (q11EdgeS001G010082P08LogP3 * (q11EdgeS001G010082P08LogY ^ 2)) = q11EdgeS001G010082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 3 q11EdgeS001G010082P08LogP3 q11EdgeS001G010082P08LogP4 q11EdgeS001G010082P08LogP3_exact hBridge19
theorem q11EdgeS001G010082P08LogP5_exact : (q11EdgeS001G010082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P08LogP5 := by
  have hBridge1 : q11EdgeS001G010082P08LogP5 = N3.frac (40866905082732341170765782489399522345752483083943213967686270456630801485648344455827718713213476540870668458849) (420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601) := rfl
  have hBridge2 : q11EdgeS001G010082P08LogP4 = N3.frac (1227714540049957683602904497718556920001475488781277782834204785796287953476796717528885121) (500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281) := rfl
  have hBridge3 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt4 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge8 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge10 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge9.trans hBridge8
  have hInt11 : (500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1227714540049957683602904497718556920001475488781277782834204785796287953476796717528885121 : Int) * (33286976532076748825569 : Int) * (420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601 : Int) = (40866905082732341170765782489399522345752483083943213967686270456630801485648344455827718713213476540870668458849 : Int) * 500263510980514268471327077216330033622161279523614101951136653111118126202185867778448918161281 * 841007186083567298634721 := rfl
  have hBridge15 : (q11EdgeS001G010082P08LogP4 * (q11EdgeS001G010082P08LogY ^ 2)) = N3.frac (40866905082732341170765782489399522345752483083943213967686270456630801485648344455827718713213476540870668458849) (420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40866905082732341170765782489399522345752483083943213967686270456630801485648344455827718713213476540870668458849 : Int) * 420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601 = (40866905082732341170765782489399522345752483083943213967686270456630801485648344455827718713213476540870668458849 : Int) * 420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601 := rfl
  have hBridge19 : (q11EdgeS001G010082P08LogP4 * (q11EdgeS001G010082P08LogY ^ 2)) = q11EdgeS001G010082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 4 q11EdgeS001G010082P08LogP4 q11EdgeS001G010082P08LogP5 q11EdgeS001G010082P08LogP4_exact hBridge19
theorem q11EdgeS001G010082P08LogP6_exact : (q11EdgeS001G010082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P08LogP6 := by
  have hBridge1 : q11EdgeS001G010082P08LogP6 = N3.frac (1360335710427519445958437510159688539377505212828010824395285671941981610814919292068444274287348181731130098083354627164604631955510081) (353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321) := rfl
  have hBridge2 : q11EdgeS001G010082P08LogP5 = N3.frac (40866905082732341170765782489399522345752483083943213967686270456630801485648344455827718713213476540870668458849) (420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601) := rfl
  have hBridge3 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hInt4 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge8 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge10 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge9.trans hBridge8
  have hInt11 : (420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40866905082732341170765782489399522345752483083943213967686270456630801485648344455827718713213476540870668458849 : Int) * (33286976532076748825569 : Int) * (353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321 : Int) = (1360335710427519445958437510159688539377505212828010824395285671941981610814919292068444274287348181731130098083354627164604631955510081 : Int) * 420725207670008075978081970914968826139454501094193502752545533329700485164680046874203078952771082869232257172984437601 * 841007186083567298634721 := rfl
  have hBridge15 : (q11EdgeS001G010082P08LogP5 * (q11EdgeS001G010082P08LogY ^ 2)) = N3.frac (1360335710427519445958437510159688539377505212828010824395285671941981610814919292068444274287348181731130098083354627164604631955510081) (353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1360335710427519445958437510159688539377505212828010824395285671941981610814919292068444274287348181731130098083354627164604631955510081 : Int) * 353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321 = (1360335710427519445958437510159688539377505212828010824395285671941981610814919292068444274287348181731130098083354627164604631955510081 : Int) * 353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321 := rfl
  have hBridge19 : (q11EdgeS001G010082P08LogP5 * (q11EdgeS001G010082P08LogY ^ 2)) = q11EdgeS001G010082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08LogY ^ 2) 5 q11EdgeS001G010082P08LogP5 q11EdgeS001G010082P08LogP6 q11EdgeS001G010082P08LogP5_exact hBridge19
def q11EdgeS001G010082P08LogPositive : QI := ⟨((318721384357 : Rat) / 1099511627776), ((159360693931 : Rat) / 549755813888)⟩
theorem q11EdgeS001G010082P08LogPositive_exact : logPos q11EdgeS001G010082P08LogArgument q11EdgeS001G010082P08LogK = q11EdgeS001G010082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G010082P08LogArgument q11EdgeS001G010082P08LogK q11EdgeS001G010082P08LogDown q11EdgeS001G010082P08LogUp q11EdgeS001G010082P08LogY q11EdgeS001G010082P08LogH0 q11EdgeS001G010082P08LogP6 q11EdgeS001G010082P08LogPositive
    q11EdgeS001G010082P08LogDown_exact q11EdgeS001G010082P08LogUp_exact q11EdgeS001G010082P08LogY_exact q11EdgeS001G010082P08LogH0_exact q11EdgeS001G010082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P08LogDown = N3.frac (367308625551) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G010082P08LogUp = N3.frac (734617251103) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G010082P08LogY = N3.frac (-182447188337) (917064439439) := rfl
  have hBridge7 : q11EdgeS001G010082P08LogH0 = N3.frac (1477516280622384290004385795904071425924100971263299414615970068226589533847886783657001889563737507483048199922254607287788) (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465) := rfl
  have hBridge8 : q11EdgeS001G010082P08LogP6 = N3.frac (1360335710427519445958437510159688539377505212828010824395285671941981610814919292068444274287348181731130098083354627164604631955510081) (353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (367308625551 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 367308625550 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G010082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (917064439439 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 917064439438 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182447188337 : Int) * 1 < (0 : Int) * 917064439439 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182447188336 rfl
  have hBridge16 : q11EdgeS001G010082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G010082P08LogY) = N3.frac (182447188337) (917064439439) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182447188337) (917064439439))
  have hInt18 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182447188337 : Int) * (1477516280622384290004385795904071425924100971263299414615970068226589533847886783657001889563737507483048199922254607287788 : Int) * (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 : Int) = (-269568691121695890136420201861317762630674594171479813114461741565691320273138436327322197354000091793390641766064415093501029996128556 : Int) * 917064439439 * 1457812844576577983264054029220366982573209846291380487037570272987412181095616362419113668571351802141889771104391076287465 := rfl
  have hBridge22 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0) = N3.frac (-269568691121695890136420201861317762630674594171479813114461741565691320273138436327322197354000091793390641766064415093501029996128556) (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-269568691121695890136420201861317762630674594171479813114461741565691320273138436327322197354000091793390641766064415093501029996128556 : Int) * (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 : Int) = (-539137382243391780272840403722635525261349188342959626228923483131382640546276872654644394708000183586781283532128830187002059992257112 : Int) * 1 * 1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) = N3.frac (-539137382243391780272840403722635525261349188342959626228923483131382640546276872654644394708000183586781283532128830187002059992257112) (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (324487591201627749751676904460266822728600350513830620399500344646912122316830002019635256314740443232823682765061466302853200226619236963676906148463875919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182447188337 : Int) * (1360335710427519445958437510159688539377505212828010824395285671941981610814919292068444274287348181731130098083354627164604631955510081 : Int) * (324487591201627749751676904460266822728600350513830620399500344646912122316830002019635256314740443232823682765061466302853200226619236963676906148463875919 : Int) = (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297 : Int) * 917064439439 * 353832923016977977648115491121713991274028572756087510835842068225674002354112778967083845618607216549430628069377598644838996337459027316544321 := rfl
  have hBridge32 : ((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) = N3.frac (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297) (324487591201627749751676904460266822728600350513830620399500344646912122316830002019635256314740443232823682765061466302853200226619236963676906148463875919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (917064439439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182447188337 : Int) * (-182447188337 : Int) * (841007186083567298634721 : Int) = (33286976532076748825569 : Int) * 917064439439 * 917064439439 := rfl
  have hBridge37 : (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) = N3.frac (33286976532076748825569) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G010082P08LogY ^ 2) = (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogY) := pow_two q11EdgeS001G010082P08LogY
  have hBridge39 : (q11EdgeS001G010082P08LogY ^ 2) = N3.frac (33286976532076748825569) (841007186083567298634721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 841007186083567298634721 - (33286976532076748825569 : Int) * 1) * (841007186083567298634721 : Int) = (807720209551490549809152 : Int) * 1 * 841007186083567298634721 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2)) = N3.frac (807720209551490549809152) (841007186083567298634721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (324487591201627749751676904460266822728600350513830620399500344646912122316830002019635256314740443232823682765061466302853200226619236963676906148463875919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (841007186083567298634721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (311644406253853205580577696170157096709133424749470067836642690278369016515798144724119982590453787249094193099598793736897210525335506393849639407114518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (807720209551490549809152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297 : Int) * 841007186083567298634721 * (311644406253853205580577696170157096709133424749470067836642690278369016515798144724119982590453787249094193099598793736897210525335506393849639407114518528 : Int) = (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297 : Int) * 324487591201627749751676904460266822728600350513830620399500344646912122316830002019635256314740443232823682765061466302853200226619236963676906148463875919 * (807720209551490549809152 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))) = N3.frac (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297) (311644406253853205580577696170157096709133424749470067836642690278369016515798144724119982590453787249094193099598793736897210525335506393849639407114518528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (311644406253853205580577696170157096709133424749470067836642690278369016515798144724119982590453787249094193099598793736897210525335506393849639407114518528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297 : Int) * (155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264 : Int) = (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297 : Int) * 1 * 311644406253853205580577696170157096709133424749470067836642690278369016515798144724119982590453787249094193099598793736897210525335506393849639407114518528 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2)))) = N3.frac (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297) (155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G010082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G010082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G010082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G010082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734617251103 : Int) * 549755813888 - (367308625551 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G010082P08LogUp - q11EdgeS001G010082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734617251102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (367308625551 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (734617251102 : Int) = (1 : Int) * 1099511627776 * (367308625551 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G010082P08LogUp - q11EdgeS001G010082P08LogDown) / q11EdgeS001G010082P08LogDown) = N3.frac (1) (734617251102) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-539137382243391780272840403722635525261349188342959626228923483131382640546276872654644394708000183586781283532128830187002059992257112 : Int) * 155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264 - (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297 : Int) * 1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135) * (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) = (-10368384787681599717405143002659513848208448379710968966981421437231366220996881948870092187167591885722834984413293116386229157472764030803806133807989357077 : Int) * 1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 * 155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) = N3.frac (-10368384787681599717405143002659513848208448379710968966981421437231366220996881948870092187167591885722834984413293116386229157472764030803806133807989357077) (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G010082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10368384787681599717405143002659513848208448379710968966981421437231366220996881948870092187167591885722834984413293116386229157472764030803806133807989357077 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560) * (2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 : Int) = (710762895462004145705435849249008210186513717973459160033964015532342890624777852937071409950002862651611469698798051034985850894972735466776945411030119155440734885778427 : Int) * 25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) + ((q11EdgeS001G010082P08LogK : Rat) * L2.lo)) = N3.frac (710762895462004145705435849249008210186513717973459160033964015532342890624777852937071409950002862651611469698798051034985850894972735466776945411030119155440734885778427) (2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-539137382243391780272840403722635525261349188342959626228923483131382640546276872654644394708000183586781283532128830187002059992257112 : Int) * 155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264 + (248189425561916335144508941890350045889068134306031359267521319123716315485340216129466162805493100168593995700863084387061037586529516353109125297 : Int) * 1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135) * (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) = (-10368384705779089281972752404971563024392933236318484645991072878949330910170497838707820864443758159910111928777274535101411309742621627249065737281978009067 : Int) * 1336908319118593519530918831825585173075364569468120199402572188129771355759691772262080742447609572405714582477976422326997975447332135 * 155822203126926602790288848085078548354566712374735033918321345139184508257899072362059991295226893624547096549799396868448605262667753196924819703557259264 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) = N3.frac (-10368384705779089281972752404971563024392933236318484645991072878949330910170497838707820864443758159910111928777274535101411309742621627249065737281978009067) (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734617251102 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10368384705779089281972752404971563024392933236318484645991072878949330910170497838707820864443758159910111928777274535101411309742621627249065737281978009067 : Int) * 734617251102 + (1 : Int) * 25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560) * (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) = (-10368384705744090561921767623489488609803850342333441198712488824878284532806404719457867600310236381747985409268800092890344165366828618350600198293636023787 : Int) * 25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 * 734617251102 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) + ((q11EdgeS001G010082P08LogUp - q11EdgeS001G010082P08LogDown) / q11EdgeS001G010082P08LogDown)) = N3.frac (-10368384705744090561921767623489488609803850342333441198712488824878284532806404719457867600310236381747985409268800092890344165366828618350600198293636023787) (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G010082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10368384705744090561921767623489488609803850342333441198712488824878284532806404719457867600310236381747985409268800092890344165366828618350600198293636023787 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560) * (2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 : Int) = (710762903276173948896533685045933576384576204365629658762471641102154994734255873734819024879193388747439475843150531059698915378296053274594400262437505226406749294947333 : Int) * 25710663515942889460397659934037960478503507541831280596523021947965443862553346939739898563712437448050270930716900483294019868340179277492595251086947778560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) + ((q11EdgeS001G010082P08LogUp - q11EdgeS001G010082P08LogDown) / q11EdgeS001G010082P08LogDown)) + ((q11EdgeS001G010082P08LogK : Rat) * L2.hi)) = N3.frac (710762903276173948896533685045933576384576204365629658762471641102154994734255873734819024879193388747439475843150531059698915378296053274594400262437505226406749294947333) (2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318721384357 : Int) * 2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 ≤ (710762895462004145705435849249008210186513717973459160033964015532342890624777852937071409950002862651611469698798051034985850894972735466776945411030119155440734885778427 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 896302593432320425512067037188351871666935671474448955416810488079546265681634205125776068383989242135908370960841701643051642371478111229591807889688780959907703634788352 rfl
  have hInt115 : (710762895462004145705435849249008210186513717973459160033964015532342890624777852937071409950002862651611469698798051034985850894972735466776945411030119155440734885778427 : Int) * 1099511627776 < ((318721384357 : Int)+1) * 2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1555657351859474299943947589699728770890542998820434829499401779602094727680158067417167749108728257411122166712812900721871822245314498699740472372967219040092296365211647 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) + ((q11EdgeS001G010082P08LogK : Rat) * L2.lo))) = N3.frac (318721384357) 1099511627776 := root129_rdn_cert (318721384357 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318721387862 : Int)-1) * 2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 < (710762903276173948896533685045933576384576204365629658762471641102154994734255873734819024879193388747439475843150531059698915378296053274594400262437505226406749294947333 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999214315693143057184985985770353180678909516908824294501850647489263082987773379866553899563528027646429303949901252343305194100510640385605030940176336760282439019921407 rfl
  have hInt119 : (710762903276173948896533685045933576384576204365629658762471641102154994734255873734819024879193388747439475843150531059698915378296053274594400262437505226406749294947333 : Int) * 1099511627776 ≤ (318721387862 : Int) * 2451959945291794725456014626888080642557478670294883784916212267681640993361792272542943817492717499547030537673654602364923464616792609929332280262656000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1452745629598651668271028641117727461878569153386059490414361620192377910374018892676389917929189471900601233723753350021618270516281969543727249322479663239717560980078592 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) + ((q11EdgeS001G010082P08LogUp - q11EdgeS001G010082P08LogDown) / q11EdgeS001G010082P08LogDown)) + ((q11EdgeS001G010082P08LogK : Rat) * L2.hi))) = N3.frac (318721387862) 1099511627776 := root129_rup_cert (318721387862 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G010082P08LogPositive.lo = N3.frac (318721384357) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G010082P08LogPositive.hi = N3.frac (159360693931) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318721384357 : Int) * 1099511627776 = (318721384357 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) + ((q11EdgeS001G010082P08LogK : Rat) * L2.lo))) = q11EdgeS001G010082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318721387862 : Int) * 549755813888 = (159360693931 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G010082P08LogY * q11EdgeS001G010082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G010082P08LogY) * q11EdgeS001G010082P08LogP6) / ((1 : Rat) - (q11EdgeS001G010082P08LogY ^ 2))))) + ((q11EdgeS001G010082P08LogUp - q11EdgeS001G010082P08LogDown) / q11EdgeS001G010082P08LogDown)) + ((q11EdgeS001G010082P08LogK : Rat) * L2.hi))) = q11EdgeS001G010082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G010082P08LogValue : QI := ⟨((318721384357 : Rat) / 1099511627776), ((159360693931 : Rat) / 549755813888)⟩
theorem q11EdgeS001G010082P08LogValue_exact : logI q11EdgeS001G010082P08LogArgument = q11EdgeS001G010082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G010082P08LogArgument q11EdgeS001G010082P08LogK q11EdgeS001G010082P08LogPositive q11EdgeS001G010082P08LogValue q11EdgeS001G010082P08LogK_exact q11EdgeS001G010082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P08LogArgument = N3.frac (130886471103036705444080025962573542321601) (97949780433508304960567109672690025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97949780433508304960567109672690025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97949780433508304960567109672690024999999 rfl
  have hInt7 : (0 : Int) * 97949780433508304960567109672690025000000 < (130886471103036705444080025962573542321601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130886471103036705444080025962573542321600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G010082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P08LogPositive.lo = N3.frac (318721384357) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G010082P08LogPositive.hi = N3.frac (159360693931) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G010082P08LogValue.lo = N3.frac (318721384357) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G010082P08LogValue.hi = N3.frac (159360693931) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318721384357 : Int) * 1099511627776 = (318721384357 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G010082P08LogPositive.lo = q11EdgeS001G010082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159360693931 : Int) * 549755813888 = (159360693931 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G010082P08LogPositive.hi = q11EdgeS001G010082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G010082P08AtanMagnitude : Rat := ((360717891305101159199 : Rat) / 27732183387500000000)
def q11EdgeS001G010082P08AtanReduced : Rat := ((27732183387500000000 : Rat) / 360717891305101159199)
def q11EdgeS001G010082P08AtanRatio : Rat := ((27732183387500000000 : Rat) / 360717891305101159199)
def q11EdgeS001G010082P08AtanDown : Rat := ((84531038889 : Rat) / 1099511627776)
def q11EdgeS001G010082P08AtanUp : Rat := ((42265519445 : Rat) / 549755813888)
def q11EdgeS001G010082P08AtanIndex : Nat := 0
theorem q11EdgeS001G010082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G010082P08AtanArgument = q11EdgeS001G010082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G010082P08AtanArgument = N3.frac (360717891305101159199) (27732183387500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (0 : Int) * 27732183387500000000 ≤ (360717891305101159199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360717891305101159199 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G010082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G010082P08AtanMagnitude = N3.frac (360717891305101159199) (27732183387500000000) := rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360717891305101159199 : Int) * 27732183387500000000 = (360717891305101159199 : Int) * 27732183387500000000 := rfl
  have hBridge11 : q11EdgeS001G010082P08AtanArgument = q11EdgeS001G010082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G010082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G010082P08AtanMagnitude = q11EdgeS001G010082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G010082P08AtanMagnitude = N3.frac (360717891305101159199) (27732183387500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt5 : (1 : Int) * 27732183387500000000 < (360717891305101159199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332985707917601159198 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G010082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (27732183387500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 27732183387500000000 * (360717891305101159199 : Int) = (27732183387500000000 : Int) * 1 * (360717891305101159199 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G010082P08AtanMagnitude) = N3.frac (27732183387500000000) (360717891305101159199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G010082P08AtanReduced = N3.frac (27732183387500000000) (360717891305101159199) := rfl
  have hInt14 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (27732183387500000000 : Int) * 360717891305101159199 = (27732183387500000000 : Int) * 360717891305101159199 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G010082P08AtanMagnitude) = q11EdgeS001G010082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G010082P08AtanIndex_exact : atIdx q11EdgeS001G010082P08AtanReduced = q11EdgeS001G010082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G010082P08AtanReduced = N3.frac (27732183387500000000) (360717891305101159199) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (360717891305101159199 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360717891305101159198 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (27732183387500000000 : Int) * 8 < (1 : Int) * 360717891305101159199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138860424205101159198 rfl
  have hBridge13 : q11EdgeS001G010082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G010082P08AtanIndex]
theorem q11EdgeS001G010082P08AtanRatio_exact : (q11EdgeS001G010082P08AtanReduced - (q11EdgeS001G010082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G010082P08AtanReduced * ((q11EdgeS001G010082P08AtanIndex : Rat) / 4)) = q11EdgeS001G010082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G010082P08AtanReduced = N3.frac (27732183387500000000) (360717891305101159199) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G010082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G010082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G010082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G010082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((27732183387500000000 : Int) * 1 - (0 : Int) * 360717891305101159199) * (360717891305101159199 : Int) = (27732183387500000000 : Int) * 360717891305101159199 * 1 := rfl
  have hBridge16 : (q11EdgeS001G010082P08AtanReduced - ((q11EdgeS001G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (27732183387500000000) (360717891305101159199) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27732183387500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 360717891305101159199 * 1 := rfl
  have hBridge22 : (q11EdgeS001G010082P08AtanReduced * ((q11EdgeS001G010082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G010082P08AtanReduced * ((q11EdgeS001G010082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (27732183387500000000 : Int) * 1 * (360717891305101159199 : Int) = (27732183387500000000 : Int) * 360717891305101159199 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P08AtanReduced - ((q11EdgeS001G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P08AtanReduced * ((q11EdgeS001G010082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (27732183387500000000) (360717891305101159199) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G010082P08AtanRatio = N3.frac (27732183387500000000) (360717891305101159199) := rfl
  have hInt35 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (360717891305101159199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (27732183387500000000 : Int) * 360717891305101159199 = (27732183387500000000 : Int) * 360717891305101159199 := rfl
  have hBridge38 : ((q11EdgeS001G010082P08AtanReduced - ((q11EdgeS001G010082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G010082P08AtanReduced * ((q11EdgeS001G010082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G010082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G010082P08AtanDown_exact : rdn q11EdgeS001G010082P08AtanRatio = q11EdgeS001G010082P08AtanDown := by
  have hBridge1 : q11EdgeS001G010082P08AtanRatio = N3.frac (27732183387500000000) (360717891305101159199) := rfl
  have hInt2 : 0 < (360717891305101159199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84531038889 : Int) * 360717891305101159199 ≤ (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 303089718870350910089 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 < ((84531038889 : Int)+1) * 360717891305101159199 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57628172434750249109 rfl
  have hBridge5 : (rdn q11EdgeS001G010082P08AtanRatio) = N3.frac (84531038889) 1099511627776 := root129_rdn_cert (84531038889 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84531038889 : Int) * 1099511627776 = (84531038889 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G010082P08AtanRatio) = q11EdgeS001G010082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G010082P08AtanUp_exact : rup q11EdgeS001G010082P08AtanRatio = q11EdgeS001G010082P08AtanUp := by
  have hBridge1 : q11EdgeS001G010082P08AtanRatio = N3.frac (27732183387500000000) (360717891305101159199) := rfl
  have hInt2 : 0 < (360717891305101159199 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84531038890 : Int)-1) * 360717891305101159199 < (27732183387500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303089718870350910088 rfl
  have hInt4 : (27732183387500000000 : Int) * 1099511627776 ≤ (84531038890 : Int) * 360717891305101159199 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57628172434750249110 rfl
  have hBridge5 : (rup q11EdgeS001G010082P08AtanRatio) = N3.frac (84531038890) 1099511627776 := root129_rup_cert (84531038890 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G010082P08AtanUp = N3.frac (42265519445) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84531038890 : Int) * 549755813888 = (42265519445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G010082P08AtanRatio) = q11EdgeS001G010082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G010082P08AtanH0 : Rat := ((90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327 : Rat) / (35 * 2 ^ 400))
def q11EdgeS001G010082P08AtanH1 : Rat := ((74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419 : Rat) / (105 * 2 ^ 320))
def q11EdgeS001G010082P08AtanH2 : Rat := ((12315952561711206390326759100639758282665510259153097389291290424935920007 : Rat) / (35 * 2 ^ 240))
def q11EdgeS001G010082P08AtanH3 : Rat := ((1454815392552124700002977601333333169975551678485 : Rat) / (7 * 2 ^ 160))
def q11EdgeS001G010082P08AtanH4 : Rat := ((1203079504267276204416277 : Rat) / (9 * 2 ^ 80))
def q11EdgeS001G010082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G010082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G010082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G010082P08AtanP1 : Rat := ((7145496535653630354321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G010082P08AtanP2 : Rat := ((51058120741038033089370288195559796003371041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G010082P08AtanP3 : Rat := ((364835624872072035294239828286865948459428254985468828239260618161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G010082P08AtanP4 : Rat := ((2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G010082P08AtanP5 : Rat := ((18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G010082P08AtanP6 : Rat := ((133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G010082P08AtanH6_exact : hsum (-q11EdgeS001G010082P08AtanDown ^ 2) 6 0 = q11EdgeS001G010082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge8 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (-7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G010082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G010082P08AtanH5_exact : hsum (-q11EdgeS001G010082P08AtanDown ^ 2) 5 1 = q11EdgeS001G010082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge8 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (-7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7145496535653630354321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH6)) = q11EdgeS001G010082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P08AtanDown ^ 2) 5 0 q11EdgeS001G010082P08AtanH6 q11EdgeS001G010082P08AtanH5 q11EdgeS001G010082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5b1f8185dec3aa83 : q11EdgeS001G010082P08AtanH4 = N3.frac (1203079504267276204416277) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanH4_exact : hsum (-q11EdgeS001G010082P08AtanDown ^ 2) 4 2 = q11EdgeS001G010082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge8 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (-7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P08AtanH4 = N3.frac (1203079504267276204416277) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b1f8185dec3aa83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7145496535653630354321 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-649590594150330032211 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH5) = N3.frac (-649590594150330032211) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-649590594150330032211 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1203079504267276204416277 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH5)) = N3.frac (1203079504267276204416277) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1203079504267276204416277 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1203079504267276204416277 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH5)) = q11EdgeS001G010082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P08AtanDown ^ 2) 4 1 q11EdgeS001G010082P08AtanH5 q11EdgeS001G010082P08AtanH4 q11EdgeS001G010082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d753ee88bb62a3c9 : q11EdgeS001G010082P08AtanH3 = N3.frac (1454815392552124700002977601333333169975551678485) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanH3_exact : hsum (-q11EdgeS001G010082P08AtanDown ^ 2) 3 3 = q11EdgeS001G010082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge8 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (-7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P08AtanH3 = N3.frac (1454815392552124700002977601333333169975551678485) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d753ee88bb62a3c9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P08AtanH4 = N3.frac (1203079504267276204416277) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5b1f8185dec3aa83
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7145496535653630354321 : Int) * (1203079504267276204416277 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-955177825539745457243890197564264240054409213 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH4) = N3.frac (-955177825539745457243890197564264240054409213) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-955177825539745457243890197564264240054409213 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1454815392552124700002977601333333169975551678485 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH4)) = N3.frac (1454815392552124700002977601333333169975551678485) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1454815392552124700002977601333333169975551678485 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1454815392552124700002977601333333169975551678485 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH4)) = q11EdgeS001G010082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P08AtanDown ^ 2) 3 2 q11EdgeS001G010082P08AtanH4 q11EdgeS001G010082P08AtanH3 q11EdgeS001G010082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3e876a55280daeb2 : q11EdgeS001G010082P08AtanH2 = N3.frac (12315952561711206390326759100639758282665510259153097389291290424935920007) (((35 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanH2_exact : hsum (-q11EdgeS001G010082P08AtanDown ^ 2) 2 4 = q11EdgeS001G010082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge8 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (-7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P08AtanH2 = N3.frac (12315952561711206390326759100639758282665510259153097389291290424935920007) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e876a55280daeb2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P08AtanH3 = N3.frac (1454815392552124700002977601333333169975551678485) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d753ee88bb62a3c9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-7145496535653630354321 : Int) * (1454815392552124700002977601333333169975551678485 : Int) * (((7 * 2 ^ 240 : Nat) : Int) : Int) = (-10395378347496783351264680912134265625375403795247063511990596822483685 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH3) = N3.frac (-10395378347496783351264680912134265625375403795247063511990596822483685) (((7 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 240 : Nat) : Int) + (-10395378347496783351264680912134265625375403795247063511990596822483685 : Int) * 5) * (((35 * 2 ^ 240 : Nat) : Int) : Int) = (12315952561711206390326759100639758282665510259153097389291290424935920007 : Int) * 5 * ((7 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH3)) = N3.frac (12315952561711206390326759100639758282665510259153097389291290424935920007) (((35 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (12315952561711206390326759100639758282665510259153097389291290424935920007 : Int) * ((35 * 2 ^ 240 : Nat) : Int) = (12315952561711206390326759100639758282665510259153097389291290424935920007 : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH3)) = q11EdgeS001G010082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P08AtanDown ^ 2) 2 3 q11EdgeS001G010082P08AtanH3 q11EdgeS001G010082P08AtanH2 q11EdgeS001G010082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f5b9b17004deb725 : q11EdgeS001G010082P08AtanH1 = N3.frac (74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419) (((105 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanH1_exact : hsum (-q11EdgeS001G010082P08AtanDown ^ 2) 1 5 = q11EdgeS001G010082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge8 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (-7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P08AtanH1 = N3.frac (74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5b9b17004deb725
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P08AtanH2 = N3.frac (12315952561711206390326759100639758282665510259153097389291290424935920007) (((35 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3e876a55280daeb2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-7145496535653630354321 : Int) * (12315952561711206390326759100639758282665510259153097389291290424935920007 : Int) * (((35 * 2 ^ 320 : Nat) : Int) : Int) = (-88003596362981879369461638122386748069942730624863861372714961417005380238585855792895522800247 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((35 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH2) = N3.frac (-88003596362981879369461638122386748069942730624863861372714961417005380238585855792895522800247) (((35 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 320 : Nat) : Int) + (-88003596362981879369461638122386748069942730624863861372714961417005380238585855792895522800247 : Int) * 3) * (((105 * 2 ^ 320 : Nat) : Int) : Int) = (74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419 : Int) * 3 * ((35 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH2)) = N3.frac (74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419) (((105 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419 : Int) * ((105 * 2 ^ 320 : Nat) : Int) = (74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419 : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH2)) = q11EdgeS001G010082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P08AtanDown ^ 2) 1 4 q11EdgeS001G010082P08AtanH2 q11EdgeS001G010082P08AtanH1 q11EdgeS001G010082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_116caf45cf4c0187 : q11EdgeS001G010082P08AtanH0 = N3.frac (90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327) (((35 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanH0_exact : hsum (-q11EdgeS001G010082P08AtanDown ^ 2) 0 6 = q11EdgeS001G010082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge8 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (-7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G010082P08AtanH0 = N3.frac (90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_116caf45cf4c0187
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G010082P08AtanH1 = N3.frac (74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419) (((105 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5b9b17004deb725
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-7145496535653630354321 : Int) * (74495535468142907245717374801567163766884830090608255364028311389526674261606661683424986474379419 : Int) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (-177435863536425763284158255434925255722475801158510996428194539721253786745931908179308407035990350993962139076520039833 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((105 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH1) = N3.frac (-177435863536425763284158255434925255722475801158510996428194539721253786745931908179308407035990350993962139076520039833) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 400 : Nat) : Int) + (-177435863536425763284158255434925255722475801158510996428194539721253786745931908179308407035990350993962139076520039833 : Int) * 1) * (((35 * 2 ^ 400 : Nat) : Int) : Int) = (90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327 : Int) * 1 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH1)) = N3.frac (90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327) (((35 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327 : Int) * ((35 * 2 ^ 400 : Nat) : Int) = (90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327 : Int) * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G010082P08AtanDown ^ 2)) * q11EdgeS001G010082P08AtanH1)) = q11EdgeS001G010082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G010082P08AtanDown ^ 2) 0 5 q11EdgeS001G010082P08AtanH1 q11EdgeS001G010082P08AtanH0 q11EdgeS001G010082P08AtanH1_exact hBridge33
theorem q11EdgeS001G010082P08AtanP0_exact : (q11EdgeS001G010082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G010082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G010082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G010082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8d76c457692a53a : q11EdgeS001G010082P08AtanP1 = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanP1_exact : (q11EdgeS001G010082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G010082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G010082P08AtanP1 = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8d76c457692a53a
  have hBridge2 : q11EdgeS001G010082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge10 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7145496535653630354321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P08AtanP0 * (q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7145496535653630354321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7145496535653630354321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P08AtanP0 * (q11EdgeS001G010082P08AtanDown ^ 2)) = q11EdgeS001G010082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08AtanDown ^ 2) 0 q11EdgeS001G010082P08AtanP0 q11EdgeS001G010082P08AtanP1 q11EdgeS001G010082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1dff93552f789ba0 : q11EdgeS001G010082P08AtanP2 = N3.frac (51058120741038033089370288195559796003371041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanP2_exact : (q11EdgeS001G010082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G010082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G010082P08AtanP2 = N3.frac (51058120741038033089370288195559796003371041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dff93552f789ba0
  have hBridge2 : q11EdgeS001G010082P08AtanP1 = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8d76c457692a53a
  have hBridge3 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge10 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7145496535653630354321 : Int) * (7145496535653630354321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (51058120741038033089370288195559796003371041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P08AtanP1 * (q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (51058120741038033089370288195559796003371041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51058120741038033089370288195559796003371041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (51058120741038033089370288195559796003371041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P08AtanP1 * (q11EdgeS001G010082P08AtanDown ^ 2)) = q11EdgeS001G010082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08AtanDown ^ 2) 1 q11EdgeS001G010082P08AtanP1 q11EdgeS001G010082P08AtanP2 q11EdgeS001G010082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9b38efcc70e43646 : q11EdgeS001G010082P08AtanP3 = N3.frac (364835624872072035294239828286865948459428254985468828239260618161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanP3_exact : (q11EdgeS001G010082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G010082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G010082P08AtanP3 = N3.frac (364835624872072035294239828286865948459428254985468828239260618161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b38efcc70e43646
  have hBridge2 : q11EdgeS001G010082P08AtanP2 = N3.frac (51058120741038033089370288195559796003371041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1dff93552f789ba0
  have hBridge3 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge10 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51058120741038033089370288195559796003371041 : Int) * (7145496535653630354321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (364835624872072035294239828286865948459428254985468828239260618161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P08AtanP2 * (q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (364835624872072035294239828286865948459428254985468828239260618161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364835624872072035294239828286865948459428254985468828239260618161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (364835624872072035294239828286865948459428254985468828239260618161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P08AtanP2 * (q11EdgeS001G010082P08AtanDown ^ 2)) = q11EdgeS001G010082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08AtanDown ^ 2) 2 q11EdgeS001G010082P08AtanP2 q11EdgeS001G010082P08AtanP3 q11EdgeS001G010082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eee08b4557f24186 : q11EdgeS001G010082P08AtanP4 = N3.frac (2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanP4_exact : (q11EdgeS001G010082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G010082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G010082P08AtanP4 = N3.frac (2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eee08b4557f24186
  have hBridge2 : q11EdgeS001G010082P08AtanP3 = N3.frac (364835624872072035294239828286865948459428254985468828239260618161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9b38efcc70e43646
  have hBridge3 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge10 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (364835624872072035294239828286865948459428254985468828239260618161 : Int) * (7145496535653630354321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P08AtanP3 * (q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P08AtanP3 * (q11EdgeS001G010082P08AtanDown ^ 2)) = q11EdgeS001G010082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08AtanDown ^ 2) 3 q11EdgeS001G010082P08AtanP3 q11EdgeS001G010082P08AtanP4 q11EdgeS001G010082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_37255d1c7b21527c : q11EdgeS001G010082P08AtanP5 = N3.frac (18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanP5_exact : (q11EdgeS001G010082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G010082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G010082P08AtanP5 = N3.frac (18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37255d1c7b21527c
  have hBridge2 : q11EdgeS001G010082P08AtanP4 = N3.frac (2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eee08b4557f24186
  have hBridge3 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge10 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2606931693606418185219444283209605217179827572401929801933377622939712180546635917423681 : Int) * (7145496535653630354321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P08AtanP4 * (q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P08AtanP4 * (q11EdgeS001G010082P08AtanDown ^ 2)) = q11EdgeS001G010082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08AtanDown ^ 2) 4 q11EdgeS001G010082P08AtanP4 q11EdgeS001G010082P08AtanP5 q11EdgeS001G010082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_519fdb430927048a : q11EdgeS001G010082P08AtanP6 = N3.frac (133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanP6_exact : (q11EdgeS001G010082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G010082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G010082P08AtanP6 = N3.frac (133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_519fdb430927048a
  have hBridge2 : q11EdgeS001G010082P08AtanP5 = N3.frac (18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_37255d1c7b21527c
  have hBridge3 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84531038889 : Int) * (84531038889 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7145496535653630354321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G010082P08AtanDown ^ 2) = (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanDown) := pow_two q11EdgeS001G010082P08AtanDown
  have hBridge10 : (q11EdgeS001G010082P08AtanDown ^ 2) = N3.frac (7145496535653630354321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18627821385350312482829135069024475930049392519711231879550944763024132866511658164049915870615560509506075601 : Int) * (7145496535653630354321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G010082P08AtanP5 * (q11EdgeS001G010082P08AtanDown ^ 2)) = N3.frac (133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G010082P08AtanP5 * (q11EdgeS001G010082P08AtanDown ^ 2)) = q11EdgeS001G010082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G010082P08AtanDown ^ 2) 5 q11EdgeS001G010082P08AtanP5 q11EdgeS001G010082P08AtanP6 q11EdgeS001G010082P08AtanP5_exact hBridge19
def q11EdgeS001G010082P08AtanSeries : QI := ⟨((119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Rat) / (455 * 2 ^ 520)), ((119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS001G010082P08AtanShifted : QI := ⟨((119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Rat) / (455 * 2 ^ 520)), ((119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Rat) / (455 * 2 ^ 520))⟩
def q11EdgeS001G010082P08AtanPositive : QI := ⟨((44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993 : Rat) / (8678436279296875 * 2 ^ 520)), ((44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351 : Rat) / (8678436279296875 * 2 ^ 520))⟩
def q11EdgeS001G010082P08AtanValue : QI := ⟨((1642743742655 : Rat) / 1099511627776), ((1642743742657 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f8e181e7a1a35d41 : q11EdgeS001G010082P08AtanSeries.lo = N3.frac (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3b5abce9ffde47b5 : q11EdgeS001G010082P08AtanSeries.hi = N3.frac (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanSeries_exact : atser q11EdgeS001G010082P08AtanRatio = q11EdgeS001G010082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G010082P08AtanRatio q11EdgeS001G010082P08AtanDown q11EdgeS001G010082P08AtanUp q11EdgeS001G010082P08AtanH0 q11EdgeS001G010082P08AtanP6 q11EdgeS001G010082P08AtanSeries
    q11EdgeS001G010082P08AtanDown_exact q11EdgeS001G010082P08AtanUp_exact q11EdgeS001G010082P08AtanH0_exact q11EdgeS001G010082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P08AtanDown = N3.frac (84531038889) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G010082P08AtanUp = N3.frac (42265519445) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G010082P08AtanH0 = N3.frac (90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327) (((35 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_116caf45cf4c0187
  have hBridge7 : q11EdgeS001G010082P08AtanP6 = N3.frac (133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_519fdb430927048a
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84531038889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84531038889 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G010082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (84531038889 : Int) * (90201309869505374874673012764670490345817226947864311952644882939201412983843509903858278957768833749262648879969642228327 : Int) * (((35 * 2 ^ 440 : Nat) : Int) : Int) = (7624810432417898358725507943169154624692975069616056929164252126140487263541025264373300829723767674331096647547866120342126254408703 : Int) * 1099511627776 * ((35 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanH0) = N3.frac (7624810432417898358725507943169154624692975069616056929164252126140487263541025264373300829723767674331096647547866120342126254408703) (((35 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84531038889 : Int) * (133105033175795267099557657459621055372027271622431047039602472630199612338864434293334931941570174792599187776598014018783843021921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (11251506735704784896694850577416968378856059660284284962025624937003961546449273741348880365455036721115729451333420167141984210970875330485769 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanP6) = N3.frac (11251506735704784896694850577416968378856059660284284962025624937003961546449273741348880365455036721115729451333420167141984210970875330485769) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11251506735704784896694850577416968378856059660284284962025624937003961546449273741348880365455036721115729451333420167141984210970875330485769 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (11251506735704784896694850577416968378856059660284284962025624937003961546449273741348880365455036721115729451333420167141984210970875330485769 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanP6) / (13 : Rat)) = N3.frac (11251506735704784896694850577416968378856059660284284962025624937003961546449273741348880365455036721115729451333420167141984210970875330485769) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((7624810432417898358725507943169154624692975069616056929164252126140487263541025264373300829723767674331096647547866120342126254408703 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (11251506735704784896694850577416968378856059660284284962025624937003961546449273741348880365455036721115729451333420167141984210970875330485769 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanH0) - ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanP6) / (13 : Rat))) = N3.frac (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((7624810432417898358725507943169154624692975069616056929164252126140487263541025264373300829723767674331096647547866120342126254408703 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (11251506735704784896694850577416968378856059660284284962025624937003961546449273741348880365455036721115729451333420167141984210970875330485769 : Int) * ((35 * 2 ^ 440 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (119831792618421171073073325689012702158053841923335191953957497376008171624783594894775150972826484602115875507199143987015602327201575537628757311386916248379 : Int) * ((35 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanH0) + ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanP6) / (13 : Rat))) = N3.frac (119831792618421171073073325689012702158053841923335191953957497376008171624783594894775150972826484602115875507199143987015602327201575537628757311386916248379) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42265519445 : Int) * 1099511627776 - (84531038889 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G010082P08AtanUp - q11EdgeS001G010082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((119831792618421171073073325689012702158053841923335191953957497376008171624783594894775150972826484602115875507199143987015602327201575537628757311386916248379 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 520 : Nat) : Int)) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Int) * ((455 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanH0) + ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P08AtanUp - q11EdgeS001G010082P08AtanDown)) = N3.frac (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G010082P08AtanSeries.lo = N3.frac (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8e181e7a1a35d41
  have hBridge52 : q11EdgeS001G010082P08AtanSeries.hi = N3.frac (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b5abce9ffde47b5
  have hInt53 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanH0) - ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanP6) / (13 : Rat))) = q11EdgeS001G010082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanH0) + ((q11EdgeS001G010082P08AtanDown * q11EdgeS001G010082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G010082P08AtanUp - q11EdgeS001G010082P08AtanDown)) = q11EdgeS001G010082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0ffbf7f94fd74903 : q11EdgeS001G010082P08AtanShifted.lo = N3.frac (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2321d2129cf5a871 : q11EdgeS001G010082P08AtanShifted.hi = N3.frac (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459) (((455 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanShifted_exact : atanS q11EdgeS001G010082P08AtanReduced = q11EdgeS001G010082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G010082P08AtanReduced q11EdgeS001G010082P08AtanRatio q11EdgeS001G010082P08AtanIndex q11EdgeS001G010082P08AtanSeries q11EdgeS001G010082P08AtanShifted
    q11EdgeS001G010082P08AtanIndex_exact q11EdgeS001G010082P08AtanRatio_exact q11EdgeS001G010082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P08AtanSeries.lo = N3.frac (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f8e181e7a1a35d41
  have hBridge5 : q11EdgeS001G010082P08AtanSeries.hi = N3.frac (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b5abce9ffde47b5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G010082P08AtanSeries.lo) = N3.frac (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 520 : Nat) : Int) + (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Int) * 1) * (((455 * 2 ^ 520 : Nat) : Int) : Int) = (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Int) * 1 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G010082P08AtanSeries.hi) = N3.frac (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459) (((455 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G010082P08AtanShifted.lo = N3.frac (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ffbf7f94fd74903
  have hBridge17 : q11EdgeS001G010082P08AtanShifted.hi = N3.frac (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2321d2129cf5a871
  have hInt18 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G010082P08AtanSeries.lo) = q11EdgeS001G010082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Int) * ((455 * 2 ^ 520 : Nat) : Int) = (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Int) * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G010082P08AtanSeries.hi) = q11EdgeS001G010082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G010082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a34bbaaac229eeb3 : q11EdgeS001G010082P08AtanPositive.lo = N3.frac (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a77a972bddb99881 : q11EdgeS001G010082P08AtanPositive.hi = N3.frac (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G010082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G010082P08AtanPositive_exact : atanP q11EdgeS001G010082P08AtanMagnitude = q11EdgeS001G010082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G010082P08AtanMagnitude q11EdgeS001G010082P08AtanReduced q11EdgeS001G010082P08AtanShifted q11EdgeS001G010082P08AtanPositive
    q11EdgeS001G010082P08AtanReduced_exact q11EdgeS001G010082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P08AtanMagnitude = N3.frac (360717891305101159199) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (1 : Int) * 27732183387500000000 < (360717891305101159199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 332985707917601159198 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G010082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G010082P08AtanShifted.lo = N3.frac (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ffbf7f94fd74903
  have hBridge24 : q11EdgeS001G010082P08AtanShifted.hi = N3.frac (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459) (((455 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2321d2129cf5a871
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (119831792619841566663467102154291328897609732592450804108870059249649088041413139035938144329981223879009764354076865240675842340619004366562833481201278278459 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993 : Int) * 100000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P08AtanShifted.hi) = N3.frac (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 520 : Nat) : Int) - (119831792618420383467601826354069933518513422735548672029781277476060829831038004617466899523664590180490293654628665885954008987789875598733989350113782244549 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) = (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351 : Int) * 200000000000000000000 * ((455 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P08AtanShifted.lo) = N3.frac (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G010082P08AtanPositive.lo = N3.frac (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a34bbaaac229eeb3
  have hBridge46 : q11EdgeS001G010082P08AtanPositive.hi = N3.frac (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a77a972bddb99881
  have hInt47 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G010082P08AtanShifted.hi) = q11EdgeS001G010082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) = (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G010082P08AtanShifted.lo) = q11EdgeS001G010082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G010082P08AtanValue_exact : atanI q11EdgeS001G010082P08AtanArgument = q11EdgeS001G010082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G010082P08AtanArgument q11EdgeS001G010082P08AtanMagnitude q11EdgeS001G010082P08AtanPositive q11EdgeS001G010082P08AtanValue
    q11EdgeS001G010082P08AtanMagnitude_exact q11EdgeS001G010082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P08AtanArgument = N3.frac (360717891305101159199) (27732183387500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (27732183387500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27732183387499999999 rfl
  have hInt7 : (0 : Int) * 27732183387500000000 ≤ (360717891305101159199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360717891305101159199 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G010082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G010082P08AtanPositive.lo = N3.frac (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a34bbaaac229eeb3
  have hBridge10 : q11EdgeS001G010082P08AtanPositive.hi = N3.frac (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351) (((8678436279296875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a77a972bddb99881
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1642743742655 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) ≤ (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12431308122408992340353784552654095122172820721449254284938555504664109926326969730158304305896708150761873365942788673053166094883768913619023196762850582627401502522605568 rfl
  have hInt13 : (44505042423529119238949806985190620607871047105955298956834283798683128421391164690325831329169500645859645058202577533994751112692815411586235881270505902672690079800874993 : Int) * 1099511627776 < ((1642743742655 : Int)+1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 17356546409445898676766241688477057162998621897542635299359395945010707620955568719279453534269019679311195459618007973130710939683788163166266404300471017372598497477394431 rfl
  have hBridge14 : (rdn q11EdgeS001G010082P08AtanPositive.lo) = N3.frac (1642743742655) 1099511627776 := root129_rdn_cert (1642743742655 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1642743742657 : Int)-1) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) < (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12447825570067112194465104266452388606991318704566308547271998323903134181773399097728114886519111457762333472175135769452580179898953993237770929443682135210893466849509375 rfl
  have hInt17 : (44505042423556226157354843589854850266567950754634216209636803872144685201511276853932375827182643564595318624843442934519052792438240411659593852317662688947539074192910351 : Int) * 1099511627776 ≤ (1642743742657 : Int) * ((8678436279296875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 17340028961787778822654921974678763678180123914425581037025953125771683365509139351709642953646616372310735353385660876731296854668603083547518671619639464789106533150490624 rfl
  have hBridge18 : (rup q11EdgeS001G010082P08AtanPositive.hi) = N3.frac (1642743742657) 1099511627776 := root129_rup_cert (1642743742657 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G010082P08AtanValue.lo = N3.frac (1642743742655) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G010082P08AtanValue.hi = N3.frac (1642743742657) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642743742655 : Int) * 1099511627776 = (1642743742655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G010082P08AtanPositive.lo) = q11EdgeS001G010082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642743742657 : Int) * 1099511627776 = (1642743742657 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G010082P08AtanPositive.hi) = q11EdgeS001G010082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G010082P08 : EV := ⟨⟨((-938022980937 : Rat) / 1099511627776), ((-234505744729 : Rat) / 274877906944)⟩, ⟨((318721384357 : Rat) / 2199023255552), ((159360693931 : Rat) / 1099511627776)⟩, ⟨((1642743742655 : Rat) / 1099511627776), ((1642743742657 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G010082P08AtU_exact : edge q11EdgeS001G010082P08U q11EdgeS001G010082Y = q11EdgeS001G010082P08 := by
  refine q11Edge082_exact q11EdgeS001G010082P08U q11EdgeS001G010082Y q11EdgeS001G010082P08LogArgument q11EdgeS001G010082P08AtanArgument q11EdgeS001G010082P08LogValue q11EdgeS001G010082P08AtanValue q11EdgeS001G010082P08
    q11EdgeS001G010082P08LogArgument_exact q11EdgeS001G010082P08AtanArgument_exact q11EdgeS001G010082P08LogValue_exact q11EdgeS001G010082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G010082P08U = N3.frac (360717891305101159199) (312969296311169005000) := rfl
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
  have hInt18 : (0 : Int) * 312969296311169005000 ≤ (360717891305101159199 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360717891305101159199 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G010082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62593859262233801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62593859262233800 rfl
  have hInt22 : (0 : Int) * 62593859262233801 ≤ (5546436677500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5546436677500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G010082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G010082P08LogValue.lo = N3.frac (318721384357) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G010082P08LogValue.hi = N3.frac (159360693931) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318721384357 : Int) * (2199023255552 : Int) = (318721384357 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.lo) = N3.frac (318721384357) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159360693931 : Int) * (1099511627776 : Int) = (159360693931 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.hi) = N3.frac (159360693931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G010082P08AtanValue.lo = N3.frac (1642743742655) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G010082P08AtanValue.hi = N3.frac (1642743742657) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318721384357 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880301871195 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880301871195) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (360717891305101159199 : Int) * (-1880301871195 : Int) * (137645352172401081958795313152000 : Int) = (-135651705198899266058128657474561 : Int) * 312969296311169005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.lo) - (1 : Rat))) = N3.frac (-135651705198899266058128657474561) (137645352172401081958795313152000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5546436677500000 : Int) * (1642743742655 : Int) * (2150708627693766905606176768 : Int) = (284730442062353538398828125 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G010082Y * q11EdgeS001G010082P08AtanValue.lo) = N3.frac (284730442062353538398828125) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137645352172401081958795313152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-135651705198899266058128657474561 : Int) * 2150708627693766905606176768 + (284730442062353538398828125 : Int) * 137645352172401081958795313152000) * (137645352172401081958795313152000 : Int) = (-117428956906908639600603657474561 : Int) * 137645352172401081958795313152000 * 2150708627693766905606176768 := rfl
  have hBridge57 : ((q11EdgeS001G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P08AtanValue.lo)) = N3.frac (-117428956906908639600603657474561) (137645352172401081958795313152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159360693931 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940150933845 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940150933845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312969296311169005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68822676086200540979397656576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (360717891305101159199 : Int) * (-940150933845 : Int) * (68822676086200540979397656576000 : Int) = (-67825852473018012126626372438031 : Int) * 312969296311169005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.hi) - (1 : Rat))) = N3.frac (-67825852473018012126626372438031) (68822676086200540979397656576000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62593859262233801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (5546436677500000 : Int) * (1642743742657 : Int) * (2150708627693766905606176768 : Int) = (284730442062700190691171875 : Int) * 62593859262233801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G010082Y * q11EdgeS001G010082P08AtanValue.hi) = N3.frac (284730442062700190691171875) (2150708627693766905606176768) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68822676086200540979397656576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2150708627693766905606176768 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68822676086200540979397656576000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-67825852473018012126626372438031 : Int) * 2150708627693766905606176768 + (284730442062700190691171875 : Int) * 68822676086200540979397656576000) * (68822676086200540979397656576000 : Int) = (-58714478327011606024508872438031 : Int) * 68822676086200540979397656576000 * 2150708627693766905606176768 := rfl
  have hBridge77 : ((q11EdgeS001G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P08AtanValue.hi)) = N3.frac (-58714478327011606024508872438031) (68822676086200540979397656576000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137645352172401081958795313152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-938022980937 : Int) * 137645352172401081958795313152000 ≤ (-117428956906908639600603657474561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125955212375768706189726962417664 rfl
  have hInt80 : (-117428956906908639600603657474561 : Int) * 1099511627776 < ((-938022980937 : Int)+1) * 137645352172401081958795313152000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11690139796632375769068350734335 rfl
  have hBridge81 : (rdn ((q11EdgeS001G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P08AtanValue.lo))) = N3.frac (-938022980937) 1099511627776 := root129_rdn_cert (-938022980937 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68822676086200540979397656576000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-938022978916 : Int)-1) * 68822676086200540979397656576000 < (-58714478327011606024508872438031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 66405956099764060454647909842943 rfl
  have hInt84 : (-58714478327011606024508872438031 : Int) * 1099511627776 ≤ (-938022978916 : Int) * 68822676086200540979397656576000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2416719986436480524749746733056 rfl
  have hBridge85 : (rup ((q11EdgeS001G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P08AtanValue.hi))) = N3.frac (-938022978916) 1099511627776 := root129_rup_cert (-938022978916 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G010082P08.g.lo = N3.frac (-938022980937) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-938022980937 : Int) * 1099511627776 = (-938022980937 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P08AtanValue.lo))) = q11EdgeS001G010082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G010082P08.g.hi = N3.frac (-234505744729) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-938022978916 : Int) * 274877906944 = (-234505744729 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G010082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G010082Y * q11EdgeS001G010082P08AtanValue.hi))) = q11EdgeS001G010082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G010082P08.l.lo = N3.frac (318721384357) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318721384357 : Int) * 2199023255552 = (318721384357 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.lo) = q11EdgeS001G010082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G010082P08.l.hi = N3.frac (159360693931) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159360693931 : Int) * 1099511627776 = (159360693931 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G010082P08LogValue.hi) = q11EdgeS001G010082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G010082P08.a.lo = N3.frac (1642743742655) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1642743742655 : Int) * 1099511627776 = (1642743742655 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G010082P08AtanValue.lo = q11EdgeS001G010082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G010082P08.a.hi = N3.frac (1642743742657) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1642743742657 : Int) * 1099511627776 = (1642743742657 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G010082P08AtanValue.hi = q11EdgeS001G010082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G010082P08_exact : edge (q11EdgeS001G010082X - pinnedEdge 8) q11EdgeS001G010082Y = q11EdgeS001G010082P08 := by
  rw [q11EdgeS001G010082P08U_exact]
  exact q11EdgeS001G010082P08AtU_exact

end Li2Lean.P0.Q11Data
end
