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
def q11EdgeS002G008082P01U : Rat := ((5072431706673859349863 : Rat) / 2511554252334616622500)
def q11EdgeS002G008082P01LogArgument : Rat := ((25881042555540189074843967335953785038118769 : Rat) / 6307904762420095106171476024053307506250000)
def q11EdgeS002G008082P01AtanArgument : Rat := ((5072431706673859349863 : Rat) / 389203207425000000000)
theorem q11EdgeS002G008082P01U_exact : q11EdgeS002G008082X - pinnedEdge 1 = q11EdgeS002G008082P01U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 32 - (12 : Int) * 5023108504669233245000) * (2511554252334616622500 : Int) = (5072431706673859349863 : Int) * 5023108504669233245000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G008082X - pinnedEdge 1) = N3.frac (5072431706673859349863) (2511554252334616622500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082P01U = N3.frac (5072431706673859349863) (2511554252334616622500) := rfl
  have hInt9 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5072431706673859349863 : Int) * 2511554252334616622500 = (5072431706673859349863 : Int) * 2511554252334616622500 := rfl
  have hBridge12 : (q11EdgeS002G008082X - pinnedEdge 1) = q11EdgeS002G008082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082P01LogArgument_exact : q11EdgeS002G008082P01U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082P01LogArgument := by
  have hBridge1 : q11EdgeS002G008082P01U = N3.frac (5072431706673859349863) (2511554252334616622500) := rfl
  have hInt2 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5072431706673859349863 : Int) * (5072431706673859349863 : Int) * (6307904762420095106171476024053307506250000 : Int) = (25729563418870281499713342335953785038118769 : Int) * 2511554252334616622500 * 2511554252334616622500 := rfl
  have hBridge6 : (q11EdgeS002G008082P01U * q11EdgeS002G008082P01U) = N3.frac (25729563418870281499713342335953785038118769) (6307904762420095106171476024053307506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01U ^ 2) = (q11EdgeS002G008082P01U * q11EdgeS002G008082P01U) := pow_two q11EdgeS002G008082P01U
  have hBridge8 : (q11EdgeS002G008082P01U ^ 2) = N3.frac (25729563418870281499713342335953785038118769) (6307904762420095106171476024053307506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25729563418870281499713342335953785038118769 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 6307904762420095106171476024053307506250000) * (6307904762420095106171476024053307506250000 : Int) = (25881042555540189074843967335953785038118769 : Int) * 6307904762420095106171476024053307506250000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082P01U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (25881042555540189074843967335953785038118769) (6307904762420095106171476024053307506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082P01LogArgument = N3.frac (25881042555540189074843967335953785038118769) (6307904762420095106171476024053307506250000) := rfl
  have hInt23 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (25881042555540189074843967335953785038118769 : Int) * 6307904762420095106171476024053307506250000 = (25881042555540189074843967335953785038118769 : Int) * 6307904762420095106171476024053307506250000 := rfl
  have hBridge26 : ((q11EdgeS002G008082P01U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082P01AtanArgument_exact : q11EdgeS002G008082P01U / q11EdgeS002G008082Y = q11EdgeS002G008082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G008082P01U = N3.frac (5072431706673859349863) (2511554252334616622500) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389203207425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5072431706673859349863 : Int) * 1004621700933846649 * (389203207425000000000 : Int) = (5072431706673859349863 : Int) * 2511554252334616622500 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082P01U / q11EdgeS002G008082Y) = N3.frac (5072431706673859349863) (389203207425000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082P01AtanArgument = N3.frac (5072431706673859349863) (389203207425000000000) := rfl
  have hInt10 : (389203207425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (389203207425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5072431706673859349863 : Int) * 389203207425000000000 = (5072431706673859349863 : Int) * 389203207425000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082P01U / q11EdgeS002G008082Y) = q11EdgeS002G008082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082P01LogK : Int := 2
def q11EdgeS002G008082P01LogDown : Rat := ((1127811385101 : Rat) / 1099511627776)
def q11EdgeS002G008082P01LogUp : Rat := ((563905692551 : Rat) / 549755813888)
def q11EdgeS002G008082P01LogY : Rat := ((28299757325 : Rat) / 2227323012877)
theorem q11EdgeS002G008082P01LogK_exact : logRed q11EdgeS002G008082P01LogArgument = q11EdgeS002G008082P01LogK := by
  have hBridge1 : q11EdgeS002G008082P01LogArgument = N3.frac (25881042555540189074843967335953785038118769) (6307904762420095106171476024053307506250000) := rfl
  have hInt2 : (6307904762420095106171476024053307506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2725138983916522610362659279398592567575329 : Int) * 25881042555540189074843967335953785038118769 + (-11181119669512210510809080813355417076265337 : Int) * 6307904762420095106171476024053307506250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082P01LogArgument.num = (25881042555540189074843967335953785038118769 : Int) ∧ q11EdgeS002G008082P01LogArgument.den = (6307904762420095106171476024053307506250000 : Nat) := N3.canonical hInt2 (2725138983916522610362659279398592567575329) (-11181119669512210510809080813355417076265337) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 25881042555540189074843967335953785038118769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (25881042555540189074843967335953785038118769 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 25881042555540189074843967335953785038118769 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6307904762420095106171476024053307506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6307904762420095106171476024053307506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6307904762420095106171476024053307506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (25881042555540189074843967335953785038118769 : Int) * 1 * (25231619049680380424685904096213230025000000 : Int) = (25881042555540189074843967335953785038118769 : Int) * 6307904762420095106171476024053307506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082P01LogArgument / pow2z (2 : Int)) = N3.frac (25881042555540189074843967335953785038118769) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (25881042555540189074843967335953785038118769 : Int) * 3 ≤ (4 : Int) * 25231619049680380424685904096213230025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23283348532100954474211714376991564985643693 rfl
  have hBridge42 : (q11EdgeS002G008082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt45 : (2 : Int) * 25231619049680380424685904096213230025000000 ≤ (25881042555540189074843967335953785038118769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27179889567259806375160093815434895064356307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G008082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G008082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 25881042555540189074843967335953785038118769 : Int) - (Nat.log2 6307904762420095106171476024053307506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G008082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G008082P01LogDown_exact : rdn (q11EdgeS002G008082P01LogArgument / pow2z q11EdgeS002G008082P01LogK) = q11EdgeS002G008082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogArgument = N3.frac (25881042555540189074843967335953785038118769) (6307904762420095106171476024053307506250000) := rfl
  have hInt10 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25881042555540189074843967335953785038118769 : Int) * 1 * (25231619049680380424685904096213230025000000 : Int) = (25881042555540189074843967335953785038118769 : Int) * 6307904762420095106171476024053307506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P01LogArgument / pow2z q11EdgeS002G008082P01LogK) = N3.frac (25881042555540189074843967335953785038118769) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25231619049680380424685904096213230025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1127811385101 : Int) * 25231619049680380424685904096213230025000000 ≤ (25881042555540189074843967335953785038118769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21112998558885907147627913233991054482327744 rfl
  have hInt18 : (25881042555540189074843967335953785038118769 : Int) * 1099511627776 < ((1127811385101 : Int)+1) * 25231619049680380424685904096213230025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4118620490794473277057990862222175542672255 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082P01LogArgument / pow2z q11EdgeS002G008082P01LogK)) = N3.frac (1127811385101) 1099511627776 := root129_rdn_cert (1127811385101 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P01LogDown = N3.frac (1127811385101) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127811385101 : Int) * 1099511627776 = (1127811385101 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082P01LogArgument / pow2z q11EdgeS002G008082P01LogK)) = q11EdgeS002G008082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P01LogUp_exact : rup (q11EdgeS002G008082P01LogArgument / pow2z q11EdgeS002G008082P01LogK) = q11EdgeS002G008082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G008082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G008082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogArgument = N3.frac (25881042555540189074843967335953785038118769) (6307904762420095106171476024053307506250000) := rfl
  have hInt10 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25881042555540189074843967335953785038118769 : Int) * 1 * (25231619049680380424685904096213230025000000 : Int) = (25881042555540189074843967335953785038118769 : Int) * 6307904762420095106171476024053307506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P01LogArgument / pow2z q11EdgeS002G008082P01LogK) = N3.frac (25881042555540189074843967335953785038118769) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25231619049680380424685904096213230025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1127811385102 : Int)-1) * 25231619049680380424685904096213230025000000 < (25881042555540189074843967335953785038118769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21112998558885907147627913233991054482327743 rfl
  have hInt18 : (25881042555540189074843967335953785038118769 : Int) * 1099511627776 ≤ (1127811385102 : Int) * 25231619049680380424685904096213230025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4118620490794473277057990862222175542672256 rfl
  have hBridge19 : (rup (q11EdgeS002G008082P01LogArgument / pow2z q11EdgeS002G008082P01LogK)) = N3.frac (1127811385102) 1099511627776 := root129_rup_cert (1127811385102 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082P01LogUp = N3.frac (563905692551) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127811385102 : Int) * 549755813888 = (563905692551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082P01LogArgument / pow2z q11EdgeS002G008082P01LogK)) = q11EdgeS002G008082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082P01LogY_exact : logCoordinate q11EdgeS002G008082P01LogDown = q11EdgeS002G008082P01LogY := by
  have hBridge1 : q11EdgeS002G008082P01LogDown = N3.frac (1127811385101) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1127811385101 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (28299757325 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082P01LogDown - (1 : Rat)) = N3.frac (28299757325) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1127811385101 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2227323012877 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082P01LogDown + (1 : Rat)) = N3.frac (2227323012877) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28299757325 : Int) * 1099511627776 * (2227323012877 : Int) = (28299757325 : Int) * 1099511627776 * (2227323012877 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082P01LogDown - (1 : Rat)) / (q11EdgeS002G008082P01LogDown + (1 : Rat))) = N3.frac (28299757325) (2227323012877) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082P01LogDown = ((q11EdgeS002G008082P01LogDown - (1 : Rat)) / (q11EdgeS002G008082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082P01LogDown = N3.frac (28299757325) (2227323012877) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt23 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28299757325 : Int) * 2227323012877 = (28299757325 : Int) * 2227323012877 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082P01LogDown = q11EdgeS002G008082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082P01LogH0 : Rat := ((297502492714342086384336381219169230562361140775757476690294597478855448803981181858456661065438016095892457853164903055463876 : Rat) / 297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251)
def q11EdgeS002G008082P01LogH1 : Rat := ((19990407308487344723669127733094848637167371570707700475905204820504573038007384319735162689198879073 : Rat) / 59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219)
def q11EdgeS002G008082P01LogH2 : Rat := ((12088836461991204290493230718745983382580603318307102994356078225484659634336 : Rat) / 60437212355548555531507350236499833710462366481717850100392665782688652656055)
def q11EdgeS002G008082P01LogH3 : Rat := ((2436814924130459860502279697949425953698765967268959 : Rat) / 17055562673639559884999579563879410908598001321230213)
def q11EdgeS002G008082P01LogH4 : Rat := ((54577853726988128806389044 : Rat) / 491135812565456194073895771)
def q11EdgeS002G008082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P01LogP1 : Rat := ((800876264653891155625 : Rat) / 4960967803691476707817129)
def q11EdgeS002G008082P01LogP2 : Rat := ((641402791285969507986758813404597969140625 : Rat) / 24611201549263434177488570799248789189896105802641)
def q11EdgeS002G008082P01LogP3 : Rat := ((513684271623686627589436841374521929642617347354891369384765625 : Rat) / 122095378496057687942439091386868350930227002993369394142207405621593237689)
def q11EdgeS002G008082P01LogP4 : Rat := ((411397540669432962208986347421303612047586194337091682550277026788968139801025390625 : Rat) / 605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881)
def q11EdgeS002G008082P01LogP5 : Rat := ((329478525659132743062004628922080706301540179164450752453216568484153012429802378148689675235748291015625 : Rat) / 3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649)
def q11EdgeS002G008082P01LogP6 : Rat := ((263871530913557462640441711757912751004217407258146287707933169590523193513625458667086289836199350372387909948825836181640625 : Rat) / 14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721)
theorem q11EdgeS002G008082P01LogH6_exact : hsum (q11EdgeS002G008082P01LogY ^ 2) 6 0 = q11EdgeS002G008082P01LogH6 := by
  have hBridge1 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt2 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge6 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge8 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082P01LogH5_exact : hsum (q11EdgeS002G008082P01LogY ^ 2) 5 1 = q11EdgeS002G008082P01LogH5 := by
  have hBridge1 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt2 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge6 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge8 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (800876264653891155625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4960967803691476707817129 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH6)) = q11EdgeS002G008082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 5 0 q11EdgeS002G008082P01LogH6 q11EdgeS002G008082P01LogH5 q11EdgeS002G008082P01LogH6_exact hBridge32
theorem q11EdgeS002G008082P01LogH4_exact : hsum (q11EdgeS002G008082P01LogY ^ 2) 4 2 = q11EdgeS002G008082P01LogH4 := by
  have hBridge1 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt2 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge6 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge8 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogH4 = N3.frac (54577853726988128806389044) (491135812565456194073895771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54570645840606243785988419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (800876264653891155625 : Int) * (1 : Int) * (54570645840606243785988419 : Int) = (800876264653891155625 : Int) * 4960967803691476707817129 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH5) = N3.frac (800876264653891155625) (54570645840606243785988419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54570645840606243785988419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491135812565456194073895771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54570645840606243785988419 + (800876264653891155625 : Int) * 9) * (491135812565456194073895771 : Int) = (54577853726988128806389044 : Int) * 9 * 54570645840606243785988419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH5)) = N3.frac (54577853726988128806389044) (491135812565456194073895771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491135812565456194073895771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491135812565456194073895771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54577853726988128806389044 : Int) * 491135812565456194073895771 = (54577853726988128806389044 : Int) * 491135812565456194073895771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH5)) = q11EdgeS002G008082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 4 1 q11EdgeS002G008082P01LogH5 q11EdgeS002G008082P01LogH4 q11EdgeS002G008082P01LogH5_exact hBridge32
theorem q11EdgeS002G008082P01LogH3_exact : hsum (q11EdgeS002G008082P01LogY ^ 2) 3 3 = q11EdgeS002G008082P01LogH3 := by
  have hBridge1 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt2 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge6 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge8 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogH3 = N3.frac (2436814924130459860502279697949425953698765967268959) (17055562673639559884999579563879410908598001321230213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P01LogH4 = N3.frac (54577853726988128806389044) (491135812565456194073895771) := rfl
  have hInt19 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491135812565456194073895771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2436508953377079983571368509125630129799714474461459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (800876264653891155625 : Int) * (54577853726988128806389044 : Int) * (2436508953377079983571368509125630129799714474461459 : Int) = (43710107625696704415884117685117699864498972500 : Int) * 4960967803691476707817129 * 491135812565456194073895771 := rfl
  have hBridge23 : ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH4) = N3.frac (43710107625696704415884117685117699864498972500) (2436508953377079983571368509125630129799714474461459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2436508953377079983571368509125630129799714474461459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17055562673639559884999579563879410908598001321230213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2436508953377079983571368509125630129799714474461459 + (43710107625696704415884117685117699864498972500 : Int) * 7) * (17055562673639559884999579563879410908598001321230213 : Int) = (2436814924130459860502279697949425953698765967268959 : Int) * 7 * 2436508953377079983571368509125630129799714474461459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH4)) = N3.frac (2436814924130459860502279697949425953698765967268959) (17055562673639559884999579563879410908598001321230213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17055562673639559884999579563879410908598001321230213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17055562673639559884999579563879410908598001321230213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2436814924130459860502279697949425953698765967268959 : Int) * 17055562673639559884999579563879410908598001321230213 = (2436814924130459860502279697949425953698765967268959 : Int) * 17055562673639559884999579563879410908598001321230213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH4)) = q11EdgeS002G008082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 3 2 q11EdgeS002G008082P01LogH4 q11EdgeS002G008082P01LogH3 q11EdgeS002G008082P01LogH4_exact hBridge32
theorem q11EdgeS002G008082P01LogH2_exact : hsum (q11EdgeS002G008082P01LogY ^ 2) 2 4 = q11EdgeS002G008082P01LogH2 := by
  have hBridge1 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt2 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge6 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge8 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogH2 = N3.frac (12088836461991204290493230718745983382580603318307102994356078225484659634336) (60437212355548555531507350236499833710462366481717850100392665782688652656055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P01LogH3 = N3.frac (2436814924130459860502279697949425953698765967268959) (17055562673639559884999579563879410908598001321230213) := rfl
  have hInt19 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17055562673639559884999579563879410908598001321230213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12087442471109711106301470047299966742092473296343570020078533156537730531211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (800876264653891155625 : Int) * (2436814924130459860502279697949425953698765967268959 : Int) * (12087442471109711106301470047299966742092473296343570020078533156537730531211 : Int) = (278798176298636838352134289203328097626004392706594855509013789385820625 : Int) * 4960967803691476707817129 * 17055562673639559884999579563879410908598001321230213 := rfl
  have hBridge23 : ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH3) = N3.frac (278798176298636838352134289203328097626004392706594855509013789385820625) (12087442471109711106301470047299966742092473296343570020078533156537730531211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12087442471109711106301470047299966742092473296343570020078533156537730531211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60437212355548555531507350236499833710462366481717850100392665782688652656055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12087442471109711106301470047299966742092473296343570020078533156537730531211 + (278798176298636838352134289203328097626004392706594855509013789385820625 : Int) * 5) * (60437212355548555531507350236499833710462366481717850100392665782688652656055 : Int) = (12088836461991204290493230718745983382580603318307102994356078225484659634336 : Int) * 5 * 12087442471109711106301470047299966742092473296343570020078533156537730531211 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH3)) = N3.frac (12088836461991204290493230718745983382580603318307102994356078225484659634336) (60437212355548555531507350236499833710462366481717850100392665782688652656055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60437212355548555531507350236499833710462366481717850100392665782688652656055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60437212355548555531507350236499833710462366481717850100392665782688652656055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12088836461991204290493230718745983382580603318307102994356078225484659634336 : Int) * 60437212355548555531507350236499833710462366481717850100392665782688652656055 = (12088836461991204290493230718745983382580603318307102994356078225484659634336 : Int) * 60437212355548555531507350236499833710462366481717850100392665782688652656055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH3)) = q11EdgeS002G008082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 2 3 q11EdgeS002G008082P01LogH3 q11EdgeS002G008082P01LogH2 q11EdgeS002G008082P01LogH3_exact hBridge32
theorem q11EdgeS002G008082P01LogH1_exact : hsum (q11EdgeS002G008082P01LogY ^ 2) 1 5 = q11EdgeS002G008082P01LogH1 := by
  have hBridge1 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt2 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge6 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge8 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogH1 = N3.frac (19990407308487344723669127733094848637167371570707700475905204820504573038007384319735162689198879073) (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P01LogH2 = N3.frac (12088836461991204290493230718745983382580603318307102994356078225484659634336) (60437212355548555531507350236499833710462366481717850100392665782688652656055) := rfl
  have hInt19 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60437212355548555531507350236499833710462366481717850100392665782688652656055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (800876264653891155625 : Int) * (12088836461991204290493230718745983382580603318307102994356078225484659634336 : Int) * (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 : Int) = (1936332437938255387464810859483078954473559337858894529860130062108659528172737042941951393908000 : Int) * 4960967803691476707817129 * 60437212355548555531507350236499833710462366481717850100392665782688652656055 := rfl
  have hBridge23 : ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH2) = N3.frac (1936332437938255387464810859483078954473559337858894529860130062108659528172737042941951393908000) (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 + (1936332437938255387464810859483078954473559337858894529860130062108659528172737042941951393908000 : Int) * 3) * (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 : Int) = (19990407308487344723669127733094848637167371570707700475905204820504573038007384319735162689198879073 : Int) * 3 * 59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH2)) = N3.frac (19990407308487344723669127733094848637167371570707700475905204820504573038007384319735162689198879073) (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19990407308487344723669127733094848637167371570707700475905204820504573038007384319735162689198879073 : Int) * 59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 = (19990407308487344723669127733094848637167371570707700475905204820504573038007384319735162689198879073 : Int) * 59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH2)) = q11EdgeS002G008082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 1 4 q11EdgeS002G008082P01LogH2 q11EdgeS002G008082P01LogH1 q11EdgeS002G008082P01LogH2_exact hBridge32
theorem q11EdgeS002G008082P01LogH0_exact : hsum (q11EdgeS002G008082P01LogY ^ 2) 0 6 = q11EdgeS002G008082P01LogH0 := by
  have hBridge1 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt2 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge6 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge8 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082P01LogH0 = N3.frac (297502492714342086384336381219169230562361140775757476690294597478855448803981181858456661065438016095892457853164903055463876) (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082P01LogH1 = N3.frac (19990407308487344723669127733094848637167371570707700475905204820504573038007384319735162689198879073) (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219) := rfl
  have hInt19 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (800876264653891155625 : Int) * (19990407308487344723669127733094848637167371570707700475905204820504573038007384319735162689198879073 : Int) * (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 : Int) = (16009842734131190669933479103067543757709223219340023916087812118076509897626539917821544144072921449759661014498598735625 : Int) * 4960967803691476707817129 * 59965412928148219404844988766706096674638694034109524744126034071327393135437634748076662213414913219 := rfl
  have hBridge23 : ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH1) = N3.frac (16009842734131190669933479103067543757709223219340023916087812118076509897626539917821544144072921449759661014498598735625) (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 + (16009842734131190669933479103067543757709223219340023916087812118076509897626539917821544144072921449759661014498598735625 : Int) * 1) * (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 : Int) = (297502492714342086384336381219169230562361140775757476690294597478855448803981181858456661065438016095892457853164903055463876 : Int) * 1 * 297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH1)) = N3.frac (297502492714342086384336381219169230562361140775757476690294597478855448803981181858456661065438016095892457853164903055463876) (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297502492714342086384336381219169230562361140775757476690294597478855448803981181858456661065438016095892457853164903055463876 : Int) * 297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 = (297502492714342086384336381219169230562361140775757476690294597478855448803981181858456661065438016095892457853164903055463876 : Int) * 297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082P01LogY ^ 2) * q11EdgeS002G008082P01LogH1)) = q11EdgeS002G008082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 0 5 q11EdgeS002G008082P01LogH1 q11EdgeS002G008082P01LogH0 q11EdgeS002G008082P01LogH1_exact hBridge32
theorem q11EdgeS002G008082P01LogP0_exact : (q11EdgeS002G008082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P01LogP0 := by
  have hBridge1 : q11EdgeS002G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082P01LogP1_exact : (q11EdgeS002G008082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P01LogP1 := by
  have hBridge1 : q11EdgeS002G008082P01LogP1 = N3.frac (800876264653891155625) (4960967803691476707817129) := rfl
  have hBridge2 : q11EdgeS002G008082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt4 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge8 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge10 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (800876264653891155625 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 1 * 4960967803691476707817129 := rfl
  have hBridge15 : (q11EdgeS002G008082P01LogP0 * (q11EdgeS002G008082P01LogY ^ 2)) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (800876264653891155625 : Int) * 4960967803691476707817129 = (800876264653891155625 : Int) * 4960967803691476707817129 := rfl
  have hBridge19 : (q11EdgeS002G008082P01LogP0 * (q11EdgeS002G008082P01LogY ^ 2)) = q11EdgeS002G008082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 0 q11EdgeS002G008082P01LogP0 q11EdgeS002G008082P01LogP1 q11EdgeS002G008082P01LogP0_exact hBridge19
theorem q11EdgeS002G008082P01LogP2_exact : (q11EdgeS002G008082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P01LogP2 := by
  have hBridge1 : q11EdgeS002G008082P01LogP2 = N3.frac (641402791285969507986758813404597969140625) (24611201549263434177488570799248789189896105802641) := rfl
  have hBridge2 : q11EdgeS002G008082P01LogP1 = N3.frac (800876264653891155625) (4960967803691476707817129) := rfl
  have hBridge3 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt4 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge8 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge10 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge9.trans hBridge8
  have hInt11 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24611201549263434177488570799248789189896105802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800876264653891155625 : Int) * (800876264653891155625 : Int) * (24611201549263434177488570799248789189896105802641 : Int) = (641402791285969507986758813404597969140625 : Int) * 4960967803691476707817129 * 4960967803691476707817129 := rfl
  have hBridge15 : (q11EdgeS002G008082P01LogP1 * (q11EdgeS002G008082P01LogY ^ 2)) = N3.frac (641402791285969507986758813404597969140625) (24611201549263434177488570799248789189896105802641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24611201549263434177488570799248789189896105802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24611201549263434177488570799248789189896105802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (641402791285969507986758813404597969140625 : Int) * 24611201549263434177488570799248789189896105802641 = (641402791285969507986758813404597969140625 : Int) * 24611201549263434177488570799248789189896105802641 := rfl
  have hBridge19 : (q11EdgeS002G008082P01LogP1 * (q11EdgeS002G008082P01LogY ^ 2)) = q11EdgeS002G008082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 1 q11EdgeS002G008082P01LogP1 q11EdgeS002G008082P01LogP2 q11EdgeS002G008082P01LogP1_exact hBridge19
theorem q11EdgeS002G008082P01LogP3_exact : (q11EdgeS002G008082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P01LogP3 := by
  have hBridge1 : q11EdgeS002G008082P01LogP3 = N3.frac (513684271623686627589436841374521929642617347354891369384765625) (122095378496057687942439091386868350930227002993369394142207405621593237689) := rfl
  have hBridge2 : q11EdgeS002G008082P01LogP2 = N3.frac (641402791285969507986758813404597969140625) (24611201549263434177488570799248789189896105802641) := rfl
  have hBridge3 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt4 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge8 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge10 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge9.trans hBridge8
  have hInt11 : (24611201549263434177488570799248789189896105802641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (122095378496057687942439091386868350930227002993369394142207405621593237689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641402791285969507986758813404597969140625 : Int) * (800876264653891155625 : Int) * (122095378496057687942439091386868350930227002993369394142207405621593237689 : Int) = (513684271623686627589436841374521929642617347354891369384765625 : Int) * 24611201549263434177488570799248789189896105802641 * 4960967803691476707817129 := rfl
  have hBridge15 : (q11EdgeS002G008082P01LogP2 * (q11EdgeS002G008082P01LogY ^ 2)) = N3.frac (513684271623686627589436841374521929642617347354891369384765625) (122095378496057687942439091386868350930227002993369394142207405621593237689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (122095378496057687942439091386868350930227002993369394142207405621593237689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (122095378496057687942439091386868350930227002993369394142207405621593237689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (513684271623686627589436841374521929642617347354891369384765625 : Int) * 122095378496057687942439091386868350930227002993369394142207405621593237689 = (513684271623686627589436841374521929642617347354891369384765625 : Int) * 122095378496057687942439091386868350930227002993369394142207405621593237689 := rfl
  have hBridge19 : (q11EdgeS002G008082P01LogP2 * (q11EdgeS002G008082P01LogY ^ 2)) = q11EdgeS002G008082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 2 q11EdgeS002G008082P01LogP2 q11EdgeS002G008082P01LogP3 q11EdgeS002G008082P01LogP2_exact hBridge19
theorem q11EdgeS002G008082P01LogP4_exact : (q11EdgeS002G008082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P01LogP4 := by
  have hBridge1 : q11EdgeS002G008082P01LogP4 = N3.frac (411397540669432962208986347421303612047586194337091682550277026788968139801025390625) (605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881) := rfl
  have hBridge2 : q11EdgeS002G008082P01LogP3 = N3.frac (513684271623686627589436841374521929642617347354891369384765625) (122095378496057687942439091386868350930227002993369394142207405621593237689) := rfl
  have hBridge3 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt4 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge8 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge10 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge9.trans hBridge8
  have hInt11 : (122095378496057687942439091386868350930227002993369394142207405621593237689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (513684271623686627589436841374521929642617347354891369384765625 : Int) * (800876264653891155625 : Int) * (605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881 : Int) = (411397540669432962208986347421303612047586194337091682550277026788968139801025390625 : Int) * 122095378496057687942439091386868350930227002993369394142207405621593237689 * 4960967803691476707817129 := rfl
  have hBridge15 : (q11EdgeS002G008082P01LogP3 * (q11EdgeS002G008082P01LogY ^ 2)) = N3.frac (411397540669432962208986347421303612047586194337091682550277026788968139801025390625) (605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (411397540669432962208986347421303612047586194337091682550277026788968139801025390625 : Int) * 605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881 = (411397540669432962208986347421303612047586194337091682550277026788968139801025390625 : Int) * 605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881 := rfl
  have hBridge19 : (q11EdgeS002G008082P01LogP3 * (q11EdgeS002G008082P01LogY ^ 2)) = q11EdgeS002G008082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 3 q11EdgeS002G008082P01LogP3 q11EdgeS002G008082P01LogP4 q11EdgeS002G008082P01LogP3_exact hBridge19
theorem q11EdgeS002G008082P01LogP5_exact : (q11EdgeS002G008082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P01LogP5 := by
  have hBridge1 : q11EdgeS002G008082P01LogP5 = N3.frac (329478525659132743062004628922080706301540179164450752453216568484153012429802378148689675235748291015625) (3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649) := rfl
  have hBridge2 : q11EdgeS002G008082P01LogP4 = N3.frac (411397540669432962208986347421303612047586194337091682550277026788968139801025390625) (605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881) := rfl
  have hBridge3 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt4 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge8 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge10 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge9.trans hBridge8
  have hInt11 : (605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (411397540669432962208986347421303612047586194337091682550277026788968139801025390625 : Int) * (800876264653891155625 : Int) * (3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649 : Int) = (329478525659132743062004628922080706301540179164450752453216568484153012429802378148689675235748291015625 : Int) * 605711241698466862675201906734405016915542363980904290344707414861892859953915502505824870842574881 * 4960967803691476707817129 := rfl
  have hBridge15 : (q11EdgeS002G008082P01LogP4 * (q11EdgeS002G008082P01LogY ^ 2)) = N3.frac (329478525659132743062004628922080706301540179164450752453216568484153012429802378148689675235748291015625) (3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (329478525659132743062004628922080706301540179164450752453216568484153012429802378148689675235748291015625 : Int) * 3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649 = (329478525659132743062004628922080706301540179164450752453216568484153012429802378148689675235748291015625 : Int) * 3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649 := rfl
  have hBridge19 : (q11EdgeS002G008082P01LogP4 * (q11EdgeS002G008082P01LogY ^ 2)) = q11EdgeS002G008082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 4 q11EdgeS002G008082P01LogP4 q11EdgeS002G008082P01LogP5 q11EdgeS002G008082P01LogP4_exact hBridge19
theorem q11EdgeS002G008082P01LogP6_exact : (q11EdgeS002G008082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P01LogP6 := by
  have hBridge1 : q11EdgeS002G008082P01LogP6 = N3.frac (263871530913557462640441711757912751004217407258146287707933169590523193513625458667086289836199350372387909948825836181640625) (14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721) := rfl
  have hBridge2 : q11EdgeS002G008082P01LogP5 = N3.frac (329478525659132743062004628922080706301540179164450752453216568484153012429802378148689675235748291015625) (3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649) := rfl
  have hBridge3 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hInt4 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge8 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge10 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge9.trans hBridge8
  have hInt11 : (3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (329478525659132743062004628922080706301540179164450752453216568484153012429802378148689675235748291015625 : Int) * (800876264653891155625 : Int) * (14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721 : Int) = (263871530913557462640441711757912751004217407258146287707933169590523193513625458667086289836199350372387909948825836181640625 : Int) * 3004913968400080355491580280202688515339428601540789259256348582492296689839227831500392318396908516913562608001519236936649 * 4960967803691476707817129 := rfl
  have hBridge15 : (q11EdgeS002G008082P01LogP5 * (q11EdgeS002G008082P01LogY ^ 2)) = N3.frac (263871530913557462640441711757912751004217407258146287707933169590523193513625458667086289836199350372387909948825836181640625) (14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (263871530913557462640441711757912751004217407258146287707933169590523193513625458667086289836199350372387909948825836181640625 : Int) * 14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721 = (263871530913557462640441711757912751004217407258146287707933169590523193513625458667086289836199350372387909948825836181640625 : Int) * 14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721 := rfl
  have hBridge19 : (q11EdgeS002G008082P01LogP5 * (q11EdgeS002G008082P01LogY ^ 2)) = q11EdgeS002G008082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01LogY ^ 2) 5 q11EdgeS002G008082P01LogP5 q11EdgeS002G008082P01LogP6 q11EdgeS002G008082P01LogP5_exact hBridge19
def q11EdgeS002G008082P01LogPositive : QI := ⟨((776094230787 : Rat) / 549755813888), ((194023557697 : Rat) / 137438953472)⟩
theorem q11EdgeS002G008082P01LogPositive_exact : logPos q11EdgeS002G008082P01LogArgument q11EdgeS002G008082P01LogK = q11EdgeS002G008082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082P01LogArgument q11EdgeS002G008082P01LogK q11EdgeS002G008082P01LogDown q11EdgeS002G008082P01LogUp q11EdgeS002G008082P01LogY q11EdgeS002G008082P01LogH0 q11EdgeS002G008082P01LogP6 q11EdgeS002G008082P01LogPositive
    q11EdgeS002G008082P01LogDown_exact q11EdgeS002G008082P01LogUp_exact q11EdgeS002G008082P01LogY_exact q11EdgeS002G008082P01LogH0_exact q11EdgeS002G008082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P01LogDown = N3.frac (1127811385101) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P01LogUp = N3.frac (563905692551) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082P01LogY = N3.frac (28299757325) (2227323012877) := rfl
  have hBridge7 : q11EdgeS002G008082P01LogH0 = N3.frac (297502492714342086384336381219169230562361140775757476690294597478855448803981181858456661065438016095892457853164903055463876) (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251) := rfl
  have hBridge8 : q11EdgeS002G008082P01LogP6 = N3.frac (263871530913557462640441711757912751004217407258146287707933169590523193513625458667086289836199350372387909948825836181640625) (14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1127811385101 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1127811385100 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2227323012877 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2227323012876 rfl
  have hInt15 : (0 : Int) * 2227323012877 ≤ (28299757325 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28299757325 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G008082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28299757325 : Int) * (297502492714342086384336381219169230562361140775757476690294597478855448803981181858456661065438016095892457853164903055463876 : Int) * (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 : Int) = (8419248347398461591710906269671176863021793562964098833389681291410166019906628940461016007181671800343200486542357239676778706103891700 : Int) * 2227323012877 * 297486482871607955193666447740066163018603431552538136666378509666737372294083555318538839521293943174442698192150404456728251 := rfl
  have hBridge21 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0) = N3.frac (8419248347398461591710906269671176863021793562964098833389681291410166019906628940461016007181671800343200486542357239676778706103891700) (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (8419248347398461591710906269671176863021793562964098833389681291410166019906628940461016007181671800343200486542357239676778706103891700 : Int) * (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 : Int) = (16838496694796923183421812539342353726043587125928197666779362582820332039813257880922032014363343600686400973084714479353557412207783400 : Int) * 1 * 662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) = N3.frac (16838496694796923183421812539342353726043587125928197666779362582820332039813257880922032014363343600686400973084714479353557412207783400) (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33203331033232314317032478981518576237963082930926458189289911093717651932737698217811132627147678479838143245781080851233034232760578471692795683837411714904317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28299757325 : Int) * (263871530913557462640441711757912751004217407258146287707933169590523193513625458667086289836199350372387909948825836181640625 : Int) * (33203331033232314317032478981518576237963082930926458189289911093717651932737698217811132627147678479838143245781080851233034232760578471692795683837411714904317 : Int) = (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125 : Int) * 2227323012877 * 14907281450095586084349515976510752597819948758576541446884797078008946147108658547275332995655868275403938927315238644864128912979927230693650060721 := rfl
  have hBridge31 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) = N3.frac (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125) (33203331033232314317032478981518576237963082930926458189289911093717651932737698217811132627147678479838143245781080851233034232760578471692795683837411714904317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2227323012877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (28299757325 : Int) * (28299757325 : Int) * (4960967803691476707817129 : Int) = (800876264653891155625 : Int) * 2227323012877 * 2227323012877 := rfl
  have hBridge36 : (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) = N3.frac (800876264653891155625) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G008082P01LogY ^ 2) = (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogY) := pow_two q11EdgeS002G008082P01LogY
  have hBridge38 : (q11EdgeS002G008082P01LogY ^ 2) = N3.frac (800876264653891155625) (4960967803691476707817129) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4960967803691476707817129 - (800876264653891155625 : Int) * 1) * (4960967803691476707817129 : Int) = (4960166927426822816661504 : Int) * 1 * 4960967803691476707817129 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2)) = N3.frac (4960166927426822816661504) (4960967803691476707817129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33203331033232314317032478981518576237963082930926458189289911093717651932737698217811132627147678479838143245781080851233034232760578471692795683837411714904317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4960967803691476707817129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33197970837241488760457660840744674105996088203112451839263225974296118168629229805504131324336374315646194428204696945830032180183046080381502883757251406856192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4960166927426822816661504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125 : Int) * 4960967803691476707817129 * (33197970837241488760457660840744674105996088203112451839263225974296118168629229805504131324336374315646194428204696945830032180183046080381502883757251406856192 : Int) = (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125 : Int) * 33203331033232314317032478981518576237963082930926458189289911093717651932737698217811132627147678479838143245781080851233034232760578471692795683837411714904317 * (4960166927426822816661504 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))) = N3.frac (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125) (33197970837241488760457660840744674105996088203112451839263225974296118168629229805504131324336374315646194428204696945830032180183046080381502883757251406856192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33197970837241488760457660840744674105996088203112451839263225974296118168629229805504131324336374315646194428204696945830032180183046080381502883757251406856192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125 : Int) * (16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096 : Int) = (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125 : Int) * 1 * 33197970837241488760457660840744674105996088203112451839263225974296118168629229805504131324336374315646194428204696945830032180183046080381502883757251406856192 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2)))) = N3.frac (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125) (16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G008082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G008082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G008082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G008082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((563905692551 : Int) * 1099511627776 - (1127811385101 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G008082P01LogUp - q11EdgeS002G008082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1127811385101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1127811385101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1127811385101 : Int) = (1 : Int) * 1099511627776 * (1127811385101 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G008082P01LogUp - q11EdgeS002G008082P01LogDown) / q11EdgeS002G008082P01LogDown) = N3.frac (1) (1127811385101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((16838496694796923183421812539342353726043587125928197666779362582820332039813257880922032014363343600686400973084714479353557412207783400 : Int) * 16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096 - (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125 : Int) * 662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127) * (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) = (13920292402186260990564266483643528229520592198931467800926655545667679611740439657798112452727826354608803600421978493030202387161307493414707577453032567877475 : Int) * 662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 * 16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) = N3.frac (13920292402186260990564266483643528229520592198931467800926655545667679611740439657798112452727826354608803600421978493030202387161307493414707577453032567877475) (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G008082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((13920292402186260990564266483643528229520592198931467800926655545667679611740439657798112452727826354608803600421978493030202387161307493414707577453032567877475 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168) * (261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 : Int) = (368731464693536131315989376314056246613959598424330711466325091969874959838564713937226099647976545259257436205178182725996380804093604579577359513067202836196183874439047095231 : Int) * 547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) + ((q11EdgeS002G008082P01LogK : Rat) * L2.lo)) = N3.frac (368731464693536131315989376314056246613959598424330711466325091969874959838564713937226099647976545259257436205178182725996380804093604579577359513067202836196183874439047095231) (261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((16838496694796923183421812539342353726043587125928197666779362582820332039813257880922032014363343600686400973084714479353557412207783400 : Int) * 16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096 + (7467500289829911745167254173556530001942502676946233571484139176729875996219614561220359967199055615861226232315724332630634307861328125 : Int) * 662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127) * (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) = (13920292402186260990564759338662657003695773237706922531906783750844358063156157610983776624543576849169844144179813630700849228092640331220661199317351415533725 : Int) * 662598489319771885523518372408590233961916832166450288276201767139402553248752209713667825495911625908831340122733639926094096391362688127 * 16598985418620744380228830420372337052998044101556225919631612987148059084314614902752065662168187157823097214102348472915016090091523040190751441878625703428096 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) = N3.frac (13920292402186260990564759338662657003695773237706922531906783750844358063156157610983776624543576849169844144179813630700849228092640331220661199317351415533725) (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1127811385101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((13920292402186260990564759338662657003695773237706922531906783750844358063156157610983776624543576849169844144179813630700849228092640331220661199317351415533725 : Int) * 1127811385101 + (1 : Int) * 547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168) * (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) = (13920292402671950819600693296551299947414180713646151767725761852869925432536192416604220663972344735627422881670521578802309470797982454061335223830223947944093 : Int) * 547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 * 1127811385101 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) + ((q11EdgeS002G008082P01LogUp - q11EdgeS002G008082P01LogDown) / q11EdgeS002G008082P01LogDown)) = N3.frac (13920292402671950819600693296551299947414180713646151767725761852869925432536192416604220663972344735627422881670521578802309470797982454061335223830223947944093) (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G008082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((13920292402671950819600693296551299947414180713646151767725761852869925432536192416604220663972344735627422881670521578802309470797982454061335223830223947944093 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168) * (261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 : Int) = (368731464693767726274357658560901845238660474337216023647939480062824329617909005250377402038461013225623372300869693612278553722302408690990847285209246856238225459962647338049 : Int) * 547766518814484564547551403872287122748935455351355455347843228575885949782382291790818166851550176208162208065377499606195530973020260326294797581994648213127168 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) + ((q11EdgeS002G008082P01LogUp - q11EdgeS002G008082P01LogDown) / q11EdgeS002G008082P01LogDown)) + ((q11EdgeS002G008082P01LogK : Rat) * L2.hi)) = N3.frac (368731464693767726274357658560901845238660474337216023647939480062824329617909005250377402038461013225623372300869693612278553722302408690990847285209246856238225459962647338049) (261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1552188461574 : Int) * 261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 ≤ (368731464693536131315989376314056246613959598424330711466325091969874959838564713937226099647976545259257436205178182725996380804093604579577359513067202836196183874439047095231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 150669693068105269685850081283336656747074900745879614873548155268893125749312701483198064678599379485126704616686776767230642770781340610899981911126129847879070571761296736256 rfl
  have hInt114 : (368731464693536131315989376314056246613959598424330711466325091969874959838564713937226099647976545259257436205178182725996380804093604579577359513067202836196183874439047095231 : Int) * 1099511627776 < ((1552188461574 : Int)+1) * 261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110525737122212153442064063171756308736082951117674126270557388142307373681526022553408803517673554574093708622495456855413558018203082228405322416836100936120929428238703263743 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) + ((q11EdgeS002G008082P01LogK : Rat) * L2.lo))) = N3.frac (1552188461574) 1099511627776 := root129_rdn_cert (1552188461574 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1552188461576 : Int)-1) * 261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 < (368731464693767726274357658560901845238660474337216023647939480062824329617909005250377402038461013225623372300869693612278553722302408690990847285209246856238225459962647338049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144115612538012812676142722014250687333436618491083465350396566697876309974599024982568543426665261277673526298440917294652760776362118320965284347435810717216690816489330049023 rfl
  have hInt118 : (368731464693767726274357658560901845238660474337216023647939480062824329617909005250377402038461013225623372300869693612278553722302408690990847285209246856238225459962647338049 : Int) * 1099511627776 ≤ (1552188461576 : Int) * 261195430190317423127914144455092965483157851863553741144105543411200499430838724036606868196272934059220413239182233622644200788984422839305304327962230784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117079817652304610451771422440842278149721233372470275793708976713324189456239699054038324769607672781546886940741316327991440012622304518340019980526420066783309183510669950976 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) + ((q11EdgeS002G008082P01LogUp - q11EdgeS002G008082P01LogDown) / q11EdgeS002G008082P01LogDown)) + ((q11EdgeS002G008082P01LogK : Rat) * L2.hi))) = N3.frac (1552188461576) 1099511627776 := root129_rup_cert (1552188461576 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G008082P01LogPositive.lo = N3.frac (776094230787) (549755813888) := rfl
  have hBridge121 : q11EdgeS002G008082P01LogPositive.hi = N3.frac (194023557697) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1552188461574 : Int) * 549755813888 = (776094230787 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) + ((q11EdgeS002G008082P01LogK : Rat) * L2.lo))) = q11EdgeS002G008082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1552188461576 : Int) * 137438953472 = (194023557697 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G008082P01LogY * q11EdgeS002G008082P01LogP6) / ((1 : Rat) - (q11EdgeS002G008082P01LogY ^ 2))))) + ((q11EdgeS002G008082P01LogUp - q11EdgeS002G008082P01LogDown) / q11EdgeS002G008082P01LogDown)) + ((q11EdgeS002G008082P01LogK : Rat) * L2.hi))) = q11EdgeS002G008082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G008082P01LogValue : QI := ⟨((776094230787 : Rat) / 549755813888), ((194023557697 : Rat) / 137438953472)⟩
theorem q11EdgeS002G008082P01LogValue_exact : logI q11EdgeS002G008082P01LogArgument = q11EdgeS002G008082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082P01LogArgument q11EdgeS002G008082P01LogK q11EdgeS002G008082P01LogPositive q11EdgeS002G008082P01LogValue q11EdgeS002G008082P01LogK_exact q11EdgeS002G008082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P01LogArgument = N3.frac (25881042555540189074843967335953785038118769) (6307904762420095106171476024053307506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6307904762420095106171476024053307506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6307904762420095106171476024053307506249999 rfl
  have hInt7 : (0 : Int) * 6307904762420095106171476024053307506250000 < (25881042555540189074843967335953785038118769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25881042555540189074843967335953785038118768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P01LogPositive.lo = N3.frac (776094230787) (549755813888) := rfl
  have hBridge10 : q11EdgeS002G008082P01LogPositive.hi = N3.frac (194023557697) (137438953472) := rfl
  have hBridge11 : q11EdgeS002G008082P01LogValue.lo = N3.frac (776094230787) (549755813888) := rfl
  have hBridge12 : q11EdgeS002G008082P01LogValue.hi = N3.frac (194023557697) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (776094230787 : Int) * 549755813888 = (776094230787 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS002G008082P01LogPositive.lo = q11EdgeS002G008082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (194023557697 : Int) * 137438953472 = (194023557697 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS002G008082P01LogPositive.hi = q11EdgeS002G008082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082P01AtanMagnitude : Rat := ((5072431706673859349863 : Rat) / 389203207425000000000)
def q11EdgeS002G008082P01AtanReduced : Rat := ((389203207425000000000 : Rat) / 5072431706673859349863)
def q11EdgeS002G008082P01AtanRatio : Rat := ((389203207425000000000 : Rat) / 5072431706673859349863)
def q11EdgeS002G008082P01AtanDown : Rat := ((84364556661 : Rat) / 1099511627776)
def q11EdgeS002G008082P01AtanUp : Rat := ((42182278331 : Rat) / 549755813888)
def q11EdgeS002G008082P01AtanIndex : Nat := 0
theorem q11EdgeS002G008082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082P01AtanArgument = q11EdgeS002G008082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082P01AtanArgument = N3.frac (5072431706673859349863) (389203207425000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (389203207425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389203207424999999999 rfl
  have hInt5 : (0 : Int) * 389203207425000000000 ≤ (5072431706673859349863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5072431706673859349863 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082P01AtanMagnitude = N3.frac (5072431706673859349863) (389203207425000000000) := rfl
  have hInt8 : (389203207425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (389203207425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5072431706673859349863 : Int) * 389203207425000000000 = (5072431706673859349863 : Int) * 389203207425000000000 := rfl
  have hBridge11 : q11EdgeS002G008082P01AtanArgument = q11EdgeS002G008082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082P01AtanMagnitude = q11EdgeS002G008082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G008082P01AtanMagnitude = N3.frac (5072431706673859349863) (389203207425000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (389203207425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389203207424999999999 rfl
  have hInt5 : (1 : Int) * 389203207425000000000 < (5072431706673859349863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4683228499248859349862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (389203207425000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 389203207425000000000 * (5072431706673859349863 : Int) = (389203207425000000000 : Int) * 1 * (5072431706673859349863 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082P01AtanMagnitude) = N3.frac (389203207425000000000) (5072431706673859349863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082P01AtanReduced = N3.frac (389203207425000000000) (5072431706673859349863) := rfl
  have hInt14 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (389203207425000000000 : Int) * 5072431706673859349863 = (389203207425000000000 : Int) * 5072431706673859349863 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082P01AtanMagnitude) = q11EdgeS002G008082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082P01AtanIndex_exact : atIdx q11EdgeS002G008082P01AtanReduced = q11EdgeS002G008082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G008082P01AtanReduced = N3.frac (389203207425000000000) (5072431706673859349863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (5072431706673859349863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5072431706673859349862 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (389203207425000000000 : Int) * 8 < (1 : Int) * 5072431706673859349863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1958806047273859349862 rfl
  have hBridge13 : q11EdgeS002G008082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082P01AtanIndex]
theorem q11EdgeS002G008082P01AtanRatio_exact : (q11EdgeS002G008082P01AtanReduced - (q11EdgeS002G008082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082P01AtanReduced * ((q11EdgeS002G008082P01AtanIndex : Rat) / 4)) = q11EdgeS002G008082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G008082P01AtanReduced = N3.frac (389203207425000000000) (5072431706673859349863) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((389203207425000000000 : Int) * 1 - (0 : Int) * 5072431706673859349863) * (5072431706673859349863 : Int) = (389203207425000000000 : Int) * 5072431706673859349863 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082P01AtanReduced - ((q11EdgeS002G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (389203207425000000000) (5072431706673859349863) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (389203207425000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5072431706673859349863 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082P01AtanReduced * ((q11EdgeS002G008082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082P01AtanReduced * ((q11EdgeS002G008082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (389203207425000000000 : Int) * 1 * (5072431706673859349863 : Int) = (389203207425000000000 : Int) * 5072431706673859349863 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P01AtanReduced - ((q11EdgeS002G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P01AtanReduced * ((q11EdgeS002G008082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (389203207425000000000) (5072431706673859349863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082P01AtanRatio = N3.frac (389203207425000000000) (5072431706673859349863) := rfl
  have hInt35 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5072431706673859349863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (389203207425000000000 : Int) * 5072431706673859349863 = (389203207425000000000 : Int) * 5072431706673859349863 := rfl
  have hBridge38 : ((q11EdgeS002G008082P01AtanReduced - ((q11EdgeS002G008082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082P01AtanReduced * ((q11EdgeS002G008082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082P01AtanDown_exact : rdn q11EdgeS002G008082P01AtanRatio = q11EdgeS002G008082P01AtanDown := by
  have hBridge1 : q11EdgeS002G008082P01AtanRatio = N3.frac (389203207425000000000) (5072431706673859349863) := rfl
  have hInt2 : 0 < (5072431706673859349863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (84364556661 : Int) * 5072431706673859349863 ≤ (389203207425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4762180467738313912557 rfl
  have hInt4 : (389203207425000000000 : Int) * 1099511627776 < ((84364556661 : Int)+1) * 5072431706673859349863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310251238935545437305 rfl
  have hBridge5 : (rdn q11EdgeS002G008082P01AtanRatio) = N3.frac (84364556661) 1099511627776 := root129_rdn_cert (84364556661 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84364556661 : Int) * 1099511627776 = (84364556661 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082P01AtanRatio) = q11EdgeS002G008082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082P01AtanUp_exact : rup q11EdgeS002G008082P01AtanRatio = q11EdgeS002G008082P01AtanUp := by
  have hBridge1 : q11EdgeS002G008082P01AtanRatio = N3.frac (389203207425000000000) (5072431706673859349863) := rfl
  have hInt2 : 0 < (5072431706673859349863 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((84364556662 : Int)-1) * 5072431706673859349863 < (389203207425000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4762180467738313912556 rfl
  have hInt4 : (389203207425000000000 : Int) * 1099511627776 ≤ (84364556662 : Int) * 5072431706673859349863 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310251238935545437306 rfl
  have hBridge5 : (rup q11EdgeS002G008082P01AtanRatio) = N3.frac (84364556662) 1099511627776 := root129_rup_cert (84364556662 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082P01AtanUp = N3.frac (42182278331) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (84364556662 : Int) * 549755813888 = (42182278331 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082P01AtanRatio) = q11EdgeS002G008082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082P01AtanH0 : Rat := ((12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961 : Rat) / (5 * 2 ^ 400))
def q11EdgeS002G008082P01AtanH1 : Rat := ((10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117 : Rat) / (15 * 2 ^ 320))
def q11EdgeS002G008082P01AtanH2 : Rat := ((1759450880464613381377923369357205226040466803834421738034884866775131001 : Rat) / (5 * 2 ^ 240))
def q11EdgeS002G008082P01AtanH3 : Rat := ((1454841576120119103647237494905206151633584106085 : Rat) / (7 * 2 ^ 160))
def q11EdgeS002G008082P01AtanH4 : Rat := ((1203102509997768836958877 : Rat) / (9 * 2 ^ 80))
def q11EdgeS002G008082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082P01AtanP1 : Rat := ((7117378420607079468921 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082P01AtanP2 : Rat := ((50657075582123325023015317651225403404904241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082P01AtanP3 : Rat := ((360545576599266361838941610256775581891614002063792471753140593961 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082P01AtanP4 : Rat := ((2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082P01AtanP5 : Rat := ((18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082P01AtanP6 : Rat := ((129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082P01AtanH6_exact : hsum (-q11EdgeS002G008082P01AtanDown ^ 2) 6 0 = q11EdgeS002G008082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge8 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (-7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082P01AtanH5_exact : hsum (-q11EdgeS002G008082P01AtanDown ^ 2) 5 1 = q11EdgeS002G008082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge8 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (-7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-7117378420607079468921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH6)) = q11EdgeS002G008082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P01AtanDown ^ 2) 5 0 q11EdgeS002G008082P01AtanH6 q11EdgeS002G008082P01AtanH5 q11EdgeS002G008082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fac596d5b5ab2276 : q11EdgeS002G008082P01AtanH4 = N3.frac (1203102509997768836958877) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanH4_exact : hsum (-q11EdgeS002G008082P01AtanDown ^ 2) 4 2 = q11EdgeS002G008082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge8 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (-7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P01AtanH4 = N3.frac (1203102509997768836958877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fac596d5b5ab2276
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7117378420607079468921 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-647034401873370860811 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH5) = N3.frac (-647034401873370860811) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-647034401873370860811 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1203102509997768836958877 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH5)) = N3.frac (1203102509997768836958877) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1203102509997768836958877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1203102509997768836958877 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH5)) = q11EdgeS002G008082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P01AtanDown ^ 2) 4 1 q11EdgeS002G008082P01AtanH5 q11EdgeS002G008082P01AtanH4 q11EdgeS002G008082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1fb58f26d5a3d8cb : q11EdgeS002G008082P01AtanH3 = N3.frac (1454841576120119103647237494905206151633584106085) (((7 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanH3_exact : hsum (-q11EdgeS002G008082P01AtanDown ^ 2) 3 3 = q11EdgeS002G008082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge8 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (-7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P01AtanH3 = N3.frac (1454841576120119103647237494905206151633584106085) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fb58f26d5a3d8cb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P01AtanH4 = N3.frac (1203102509997768836958877) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_fac596d5b5ab2276
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7117378420607079468921 : Int) * (1203102509997768836958877 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (-951437315826259222349619687296695431764062413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH4) = N3.frac (-951437315826259222349619687296695431764062413) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 160 : Nat) : Int) + (-951437315826259222349619687296695431764062413 : Int) * 7) * (((7 * 2 ^ 160 : Nat) : Int) : Int) = (1454841576120119103647237494905206151633584106085 : Int) * 7 * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH4)) = N3.frac (1454841576120119103647237494905206151633584106085) (((7 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (1454841576120119103647237494905206151633584106085 : Int) * ((7 * 2 ^ 160 : Nat) : Int) = (1454841576120119103647237494905206151633584106085 : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH4)) = q11EdgeS002G008082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P01AtanDown ^ 2) 3 2 q11EdgeS002G008082P01AtanH4 q11EdgeS002G008082P01AtanH3 q11EdgeS002G008082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f0f548e8246b1c3c : q11EdgeS002G008082P01AtanH2 = N3.frac (1759450880464613381377923369357205226040466803834421738034884866775131001) (((5 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanH2_exact : hsum (-q11EdgeS002G008082P01AtanDown ^ 2) 2 4 = q11EdgeS002G008082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge8 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (-7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P01AtanH2 = N3.frac (1759450880464613381377923369357205226040466803834421738034884866775131001) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0f548e8246b1c3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P01AtanH3 = N3.frac (1454841576120119103647237494905206151633584106085) (((7 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1fb58f26d5a3d8cb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-7117378420607079468921 : Int) * (1454841576120119103647237494905206151633584106085 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (-1479236862754189641074826277142657957403418608239444017344266903497755 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((7 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH3) = N3.frac (-1479236862754189641074826277142657957403418608239444017344266903497755) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 240 : Nat) : Int) + (-1479236862754189641074826277142657957403418608239444017344266903497755 : Int) * 5) * (((5 * 2 ^ 240 : Nat) : Int) : Int) = (1759450880464613381377923369357205226040466803834421738034884866775131001 : Int) * 5 * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH3)) = N3.frac (1759450880464613381377923369357205226040466803834421738034884866775131001) (((5 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (1759450880464613381377923369357205226040466803834421738034884866775131001 : Int) * ((5 * 2 ^ 240 : Nat) : Int) = (1759450880464613381377923369357205226040466803834421738034884866775131001 : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH3)) = q11EdgeS002G008082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P01AtanDown ^ 2) 2 3 q11EdgeS002G008082P01AtanH3 q11EdgeS002G008082P01AtanH2 q11EdgeS002G008082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6588951579aa4b0 : q11EdgeS002G008082P01AtanH1 = N3.frac (10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117) (((15 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanH1_exact : hsum (-q11EdgeS002G008082P01AtanDown ^ 2) 1 5 = q11EdgeS002G008082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge8 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (-7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P01AtanH1 = N3.frac (10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6588951579aa4b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P01AtanH2 = N3.frac (1759450880464613381377923369357205226040466803834421738034884866775131001) (((5 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f0f548e8246b1c3c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((5 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt22 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-7117378420607079468921 : Int) * (1759450880464613381377923369357205226040466803834421738034884866775131001 : Int) * (((5 * 2 ^ 320 : Nat) : Int) : Int) = (-12522677728736965360367504998777161497594847550106938878395113793115248070283624786017283119921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((5 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH2) = N3.frac (-12522677728736965360367504998777161497594847550106938878395113793115248070283624786017283119921) (((5 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 320 : Nat) : Int) + (-12522677728736965360367504998777161497594847550106938878395113793115248070283624786017283119921 : Int) * 3) * (((15 * 2 ^ 320 : Nat) : Int) : Int) = (10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117 : Int) * 3 * ((5 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH2)) = N3.frac (10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117) (((15 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt31 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt32 : (10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117 : Int) * ((15 * 2 ^ 320 : Nat) : Int) = (10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117 : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH2)) = q11EdgeS002G008082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P01AtanDown ^ 2) 1 4 q11EdgeS002G008082P01AtanH2 q11EdgeS002G008082P01AtanH1 q11EdgeS002G008082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e212457d861b604 : q11EdgeS002G008082P01AtanH0 = N3.frac (12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961) (((5 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanH0_exact : hsum (-q11EdgeS002G008082P01AtanDown ^ 2) 0 6 = q11EdgeS002G008082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge8 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (-7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082P01AtanH0 = N3.frac (12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e212457d861b604
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082P01AtanH1 = N3.frac (10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117) (((15 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6588951579aa4b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((15 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 15 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 14)
  have hInt22 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt23 : (-7117378420607079468921 : Int) * (10642367146418339515894006015851429088520738069132943033100022697731752884692351875756758585323117 : Int) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (-25248584757365210852655729741724913577142678511472445873126540429942089877964710610705039150511117613296501711181448919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((15 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH1) = N3.frac (-25248584757365210852655729741724913577142678511472445873126540429942089877964710610705039150511117613296501711181448919) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt27 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt28 : ((1 : Int) * ((5 * 2 ^ 400 : Nat) : Int) + (-25248584757365210852655729741724913577142678511472445873126540429942089877964710610705039150511117613296501711181448919 : Int) * 1) * (((5 * 2 ^ 400 : Nat) : Int) : Int) = (12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961 : Int) * 1 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH1)) = N3.frac (12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961) (((5 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt31 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt32 : (12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961 : Int) * ((5 * 2 ^ 400 : Nat) : Int) = (12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961 : Int) * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082P01AtanDown ^ 2)) * q11EdgeS002G008082P01AtanH1)) = q11EdgeS002G008082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082P01AtanDown ^ 2) 0 5 q11EdgeS002G008082P01AtanH1 q11EdgeS002G008082P01AtanH0 q11EdgeS002G008082P01AtanH1_exact hBridge33
theorem q11EdgeS002G008082P01AtanP0_exact : (q11EdgeS002G008082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a285c62f1c2c142b : q11EdgeS002G008082P01AtanP1 = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanP1_exact : (q11EdgeS002G008082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G008082P01AtanP1 = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a285c62f1c2c142b
  have hBridge2 : q11EdgeS002G008082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge10 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7117378420607079468921 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P01AtanP0 * (q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7117378420607079468921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7117378420607079468921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P01AtanP0 * (q11EdgeS002G008082P01AtanDown ^ 2)) = q11EdgeS002G008082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01AtanDown ^ 2) 0 q11EdgeS002G008082P01AtanP0 q11EdgeS002G008082P01AtanP1 q11EdgeS002G008082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba429f853aabbe04 : q11EdgeS002G008082P01AtanP2 = N3.frac (50657075582123325023015317651225403404904241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanP2_exact : (q11EdgeS002G008082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G008082P01AtanP2 = N3.frac (50657075582123325023015317651225403404904241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba429f853aabbe04
  have hBridge2 : q11EdgeS002G008082P01AtanP1 = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a285c62f1c2c142b
  have hBridge3 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge10 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7117378420607079468921 : Int) * (7117378420607079468921 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (50657075582123325023015317651225403404904241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P01AtanP1 * (q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (50657075582123325023015317651225403404904241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50657075582123325023015317651225403404904241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (50657075582123325023015317651225403404904241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P01AtanP1 * (q11EdgeS002G008082P01AtanDown ^ 2)) = q11EdgeS002G008082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01AtanDown ^ 2) 1 q11EdgeS002G008082P01AtanP1 q11EdgeS002G008082P01AtanP2 q11EdgeS002G008082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5b16f04caa6c7d03 : q11EdgeS002G008082P01AtanP3 = N3.frac (360545576599266361838941610256775581891614002063792471753140593961) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanP3_exact : (q11EdgeS002G008082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G008082P01AtanP3 = N3.frac (360545576599266361838941610256775581891614002063792471753140593961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b16f04caa6c7d03
  have hBridge2 : q11EdgeS002G008082P01AtanP2 = N3.frac (50657075582123325023015317651225403404904241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba429f853aabbe04
  have hBridge3 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge10 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50657075582123325023015317651225403404904241 : Int) * (7117378420607079468921 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (360545576599266361838941610256775581891614002063792471753140593961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P01AtanP2 * (q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (360545576599266361838941610256775581891614002063792471753140593961) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (360545576599266361838941610256775581891614002063792471753140593961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (360545576599266361838941610256775581891614002063792471753140593961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P01AtanP2 * (q11EdgeS002G008082P01AtanDown ^ 2)) = q11EdgeS002G008082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01AtanDown ^ 2) 2 q11EdgeS002G008082P01AtanP2 q11EdgeS002G008082P01AtanP3 q11EdgeS002G008082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8fabb8e694bf1bb0 : q11EdgeS002G008082P01AtanP4 = N3.frac (2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanP4_exact : (q11EdgeS002G008082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G008082P01AtanP4 = N3.frac (2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8fabb8e694bf1bb0
  have hBridge2 : q11EdgeS002G008082P01AtanP3 = N3.frac (360545576599266361838941610256775581891614002063792471753140593961) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5b16f04caa6c7d03
  have hBridge3 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge10 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (360545576599266361838941610256775581891614002063792471753140593961 : Int) * (7117378420607079468921 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P01AtanP3 * (q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P01AtanP3 * (q11EdgeS002G008082P01AtanDown ^ 2)) = q11EdgeS002G008082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01AtanDown ^ 2) 3 q11EdgeS002G008082P01AtanP3 q11EdgeS002G008082P01AtanP4 q11EdgeS002G008082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a7404ee5d849d21f : q11EdgeS002G008082P01AtanP5 = N3.frac (18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanP5_exact : (q11EdgeS002G008082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G008082P01AtanP5 = N3.frac (18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7404ee5d849d21f
  have hBridge2 : q11EdgeS002G008082P01AtanP4 = N3.frac (2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8fabb8e694bf1bb0
  have hBridge3 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge10 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2566139306532955208748092880665029679029728163955313774770676962399058207215690379786081 : Int) * (7117378420607079468921 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P01AtanP4 * (q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P01AtanP4 * (q11EdgeS002G008082P01AtanDown ^ 2)) = q11EdgeS002G008082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01AtanDown ^ 2) 4 q11EdgeS002G008082P01AtanP4 q11EdgeS002G008082P01AtanP5 q11EdgeS002G008082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_812063f3ffbd0678 : q11EdgeS002G008082P01AtanP6 = N3.frac (129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanP6_exact : (q11EdgeS002G008082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G008082P01AtanP6 = N3.frac (129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_812063f3ffbd0678
  have hBridge2 : q11EdgeS002G008082P01AtanP5 = N3.frac (18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a7404ee5d849d21f
  have hBridge3 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (84364556661 : Int) * (84364556661 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7117378420607079468921 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082P01AtanDown ^ 2) = (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanDown) := pow_two q11EdgeS002G008082P01AtanDown
  have hBridge10 : (q11EdgeS002G008082P01AtanDown ^ 2) = N3.frac (7117378420607079468921) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18264184524589270908957601158912390405451421019443842569226544962133906691257712736998124811630922847067888601 : Int) * (7117378420607079468921 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082P01AtanP5 * (q11EdgeS002G008082P01AtanDown ^ 2)) = N3.frac (129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082P01AtanP5 * (q11EdgeS002G008082P01AtanDown ^ 2)) = q11EdgeS002G008082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082P01AtanDown ^ 2) 5 q11EdgeS002G008082P01AtanP5 q11EdgeS002G008082P01AtanP6 q11EdgeS002G008082P01AtanP5_exact hBridge19
def q11EdgeS002G008082P01AtanSeries : QI := ⟨((17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Rat) / (65 * 2 ^ 520)), ((17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS002G008082P01AtanShifted : QI := ⟨((17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Rat) / (65 * 2 ^ 520)), ((17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Rat) / (65 * 2 ^ 520))⟩
def q11EdgeS002G008082P01AtanPositive : QI := ⟨((6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499 : Rat) / (1239776611328125 * 2 ^ 520)), ((6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693 : Rat) / (1239776611328125 * 2 ^ 520))⟩
def q11EdgeS002G008082P01AtanValue : QI := ⟨((821454624283 : Rat) / 549755813888), ((205363656071 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_00ee765206b77646 : q11EdgeS002G008082P01AtanSeries.lo = N3.frac (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f7299c015e7acf36 : q11EdgeS002G008082P01AtanSeries.hi = N3.frac (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanSeries_exact : atser q11EdgeS002G008082P01AtanRatio = q11EdgeS002G008082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082P01AtanRatio q11EdgeS002G008082P01AtanDown q11EdgeS002G008082P01AtanUp q11EdgeS002G008082P01AtanH0 q11EdgeS002G008082P01AtanP6 q11EdgeS002G008082P01AtanSeries
    q11EdgeS002G008082P01AtanDown_exact q11EdgeS002G008082P01AtanUp_exact q11EdgeS002G008082P01AtanH0_exact q11EdgeS002G008082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P01AtanDown = N3.frac (84364556661) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082P01AtanUp = N3.frac (42182278331) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082P01AtanH0 = N3.frac (12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961) (((5 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1e212457d861b604
  have hBridge7 : q11EdgeS002G008082P01AtanP6 = N3.frac (129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_812063f3ffbd0678
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (84364556661 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84364556661 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((5 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt14 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt15 : (84364556661 : Int) * (12886000805677177737426940130273334458071386285634645118280170242273296020206241262537521727250178039566219358152556017961 : Int) * (((5 * 2 ^ 440 : Nat) : Int) : Int) = (1087121745104243911703722870968299446305367197077242348425774469276991579543915241899182928397116232941322212902416364459247318188221 : Int) * 1099511627776 * ((5 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanH0) = N3.frac (1087121745104243911703722870968299446305367197077242348425774469276991579543915241899182928397116232941322212902416364459247318188221) (((5 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (84364556661 : Int) * (129993112805297447572411416632474613595633662415432070039839111566361167727999227421885289676690494234823724409580489533927869669521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10966811330802281176681379858893682351332917055045664993672527255064177196378915457997866472371553571833879937299101980525175242621327749229381 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanP6) = N3.frac (10966811330802281176681379858893682351332917055045664993672527255064177196378915457997866472371553571833879937299101980525175242621327749229381) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (10966811330802281176681379858893682351332917055045664993672527255064177196378915457997866472371553571833879937299101980525175242621327749229381 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10966811330802281176681379858893682351332917055045664993672527255064177196378915457997866472371553571833879937299101980525175242621327749229381 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanP6) / (13 : Rat)) = N3.frac (10966811330802281176681379858893682351332917055045664993672527255064177196378915457997866472371553571833879937299101980525175242621327749229381) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : ((1087121745104243911703722870968299446305367197077242348425774469276991579543915241899182928397116232941322212902416364459247318188221 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10966811330802281176681379858893682351332917055045664993672527255064177196378915457997866472371553571833879937299101980525175242621327749229381 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanH0) - ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanP6) / (13 : Rat))) = N3.frac (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((5 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt37 : ((1087121745104243911703722870968299446305367197077242348425774469276991579543915241899182928397116232941322212902416364459247318188221 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10966811330802281176681379858893682351332917055045664993672527255064177196378915457997866472371553571833879937299101980525175242621327749229381 : Int) * ((5 * 2 ^ 440 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (17085244107373497514356353596757253615497562508053226909608196760526318858718313768150518235336832775687772687475377481946622307178345204955693597707155134553 : Int) * ((5 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanH0) + ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanP6) / (13 : Rat))) = N3.frac (17085244107373497514356353596757253615497562508053226909608196760526318858718313768150518235336832775687772687475377481946622307178345204955693597707155134553) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((42182278331 : Int) * 1099511627776 - (84364556661 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G008082P01AtanUp - q11EdgeS002G008082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt47 : ((17085244107373497514356353596757253615497562508053226909608196760526318858718313768150518235336832775687772687475377481946622307178345204955693597707155134553 : Int) * 1099511627776 + (1 : Int) * ((65 * 2 ^ 520 : Nat) : Int)) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanH0) + ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P01AtanUp - q11EdgeS002G008082P01AtanDown)) = N3.frac (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082P01AtanSeries.lo = N3.frac (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ee765206b77646
  have hBridge52 : q11EdgeS002G008082P01AtanSeries.hi = N3.frac (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7299c015e7acf36
  have hInt53 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt54 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt55 : (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanH0) - ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanP6) / (13 : Rat))) = q11EdgeS002G008082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt58 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt59 : (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanH0) + ((q11EdgeS002G008082P01AtanDown * q11EdgeS002G008082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G008082P01AtanUp - q11EdgeS002G008082P01AtanDown)) = q11EdgeS002G008082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_90816604522af0fd : q11EdgeS002G008082P01AtanShifted.lo = N3.frac (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fa5a2cceabab65b9 : q11EdgeS002G008082P01AtanShifted.hi = N3.frac (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993) (((65 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanShifted_exact : atanS q11EdgeS002G008082P01AtanReduced = q11EdgeS002G008082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082P01AtanReduced q11EdgeS002G008082P01AtanRatio q11EdgeS002G008082P01AtanIndex q11EdgeS002G008082P01AtanSeries q11EdgeS002G008082P01AtanShifted
    q11EdgeS002G008082P01AtanIndex_exact q11EdgeS002G008082P01AtanRatio_exact q11EdgeS002G008082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P01AtanSeries.lo = N3.frac (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ee765206b77646
  have hBridge5 : q11EdgeS002G008082P01AtanSeries.hi = N3.frac (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f7299c015e7acf36
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt8 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt9 : ((0 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Int) * 1) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Int) * 1 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082P01AtanSeries.lo) = N3.frac (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt13 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt14 : ((0 : Int) * ((65 * 2 ^ 520 : Nat) : Int) + (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Int) * 1) * (((65 * 2 ^ 520 : Nat) : Int) : Int) = (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Int) * 1 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082P01AtanSeries.hi) = N3.frac (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993) (((65 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082P01AtanShifted.lo = N3.frac (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90816604522af0fd
  have hBridge17 : q11EdgeS002G008082P01AtanShifted.hi = N3.frac (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa5a2cceabab65b9
  have hInt18 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt19 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt20 : (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082P01AtanSeries.lo) = q11EdgeS002G008082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt23 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt24 : (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) = (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Int) * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082P01AtanSeries.hi) = q11EdgeS002G008082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b6bc991ee248b844 : q11EdgeS002G008082P01AtanPositive.lo = N3.frac (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5054dad2f9fca6ba : q11EdgeS002G008082P01AtanPositive.hi = N3.frac (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082P01AtanPositive_exact : atanP q11EdgeS002G008082P01AtanMagnitude = q11EdgeS002G008082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082P01AtanMagnitude q11EdgeS002G008082P01AtanReduced q11EdgeS002G008082P01AtanShifted q11EdgeS002G008082P01AtanPositive
    q11EdgeS002G008082P01AtanReduced_exact q11EdgeS002G008082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P01AtanMagnitude = N3.frac (5072431706673859349863) (389203207425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (389203207425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389203207424999999999 rfl
  have hInt7 : (1 : Int) * 389203207425000000000 < (5072431706673859349863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4683228499248859349862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082P01AtanShifted.lo = N3.frac (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90816604522af0fd
  have hBridge24 : q11EdgeS002G008082P01AtanShifted.hi = N3.frac (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993) (((65 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fa5a2cceabab65b9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt32 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt33 : ((157079632679489661923 : Int) * ((65 * 2 ^ 520 : Nat) : Int) - (17085244107576411170126893091797057435434118317926885788881419885332164061093962931173803000644652672386899665600766232469513737666549323374847336252063995993 : Int) * 100000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499 : Int) * 100000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P01AtanShifted.hi) = N3.frac (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((65 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 65 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 64)
  have hInt42 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt43 : ((314159265358979323847 : Int) * ((65 * 2 ^ 520 : Nat) : Int) - (17085244107373387846243045573945486801698973571229713580437646303876382133445763126378554446182252797023048971939659143147249316158539953203267384429662840743 : Int) * 200000000000000000000) * (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) = (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693 : Int) * 200000000000000000000 * ((65 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P01AtanShifted.lo) = N3.frac (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082P01AtanPositive.lo = N3.frac (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6bc991ee248b844
  have hBridge46 : q11EdgeS002G008082P01AtanPositive.hi = N3.frac (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5054dad2f9fca6ba
  have hInt47 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt48 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt49 : (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082P01AtanShifted.hi) = q11EdgeS002G008082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt52 : (((1239776611328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt53 : (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) = (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082P01AtanShifted.lo) = q11EdgeS002G008082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082P01AtanValue_exact : atanI q11EdgeS002G008082P01AtanArgument = q11EdgeS002G008082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082P01AtanArgument q11EdgeS002G008082P01AtanMagnitude q11EdgeS002G008082P01AtanPositive q11EdgeS002G008082P01AtanValue
    q11EdgeS002G008082P01AtanMagnitude_exact q11EdgeS002G008082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P01AtanArgument = N3.frac (5072431706673859349863) (389203207425000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (389203207425000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389203207424999999999 rfl
  have hInt7 : (0 : Int) * 389203207425000000000 ≤ (5072431706673859349863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5072431706673859349863 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082P01AtanPositive.lo = N3.frac (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b6bc991ee248b844
  have hBridge10 : q11EdgeS002G008082P01AtanPositive.hi = N3.frac (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693) (((1239776611328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5054dad2f9fca6ba
  have hInt11 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt12 : (1642909248566 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) ≤ (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3687855614467377269192625098218610867167988929248844602076985751629420421175361004508099207060866645579046735193603630833114180044452478625749585172503591803914500360372224 rfl
  have hInt13 : (6358503756064088481433406532769540886403548264845907433468337518083632177606823768163071956406267903556681021342584878724488539870404488029238417215052823139065153001687499 : Int) * 1099511627776 < ((1642909248566 : Int)+1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 567552175797607161824521507657268030713645730607139624251293026895553514150715916840151912962808758717105954172224461478868253465198532343577500693685208196085499639627775 rfl
  have hBridge14 : (rdn q11EdgeS002G008082P01AtanPositive.lo) = N3.frac (1642909248566) 1099511627776 := root129_rdn_cert (1642909248566 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1239776611328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1239776611328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1239776611328124)
  have hInt16 : ((1642909248568 : Int)-1) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) < (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3690155544893330467374670259746794967508140848338051929890233276541150633690490467530893246886704908150907048871019034759089067916176842387515133037639070744413352407072767 rfl
  have hInt17 : (6358503756067960844047072631128129957914239023103733258325096719471592021369694558967227293201398041645551387158102179416209026933032757407950351779115992806681868997424693 : Int) * 1099511627776 ≤ (1642909248568 : Int) * ((1239776611328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 565252245371653963642476346129083930373493811517932296438045501983823301635586453817357873136970496145245640494809057552893365593474168581811952828549729255586647592927232 rfl
  have hBridge18 : (rup q11EdgeS002G008082P01AtanPositive.hi) = N3.frac (1642909248568) 1099511627776 := root129_rup_cert (1642909248568 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082P01AtanValue.lo = N3.frac (821454624283) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G008082P01AtanValue.hi = N3.frac (205363656071) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1642909248566 : Int) * 549755813888 = (821454624283 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082P01AtanPositive.lo) = q11EdgeS002G008082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1642909248568 : Int) * 137438953472 = (205363656071 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082P01AtanPositive.hi) = q11EdgeS002G008082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082P01 : EV := ⟨⟨((-199296333933 : Rat) / 549755813888), ((-398592667863 : Rat) / 1099511627776)⟩, ⟨((776094230787 : Rat) / 1099511627776), ((194023557697 : Rat) / 274877906944)⟩, ⟨((821454624283 : Rat) / 549755813888), ((205363656071 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G008082P01AtU_exact : edge q11EdgeS002G008082P01U q11EdgeS002G008082Y = q11EdgeS002G008082P01 := by
  refine q11Edge082_exact q11EdgeS002G008082P01U q11EdgeS002G008082Y q11EdgeS002G008082P01LogArgument q11EdgeS002G008082P01AtanArgument q11EdgeS002G008082P01LogValue q11EdgeS002G008082P01AtanValue q11EdgeS002G008082P01
    q11EdgeS002G008082P01LogArgument_exact q11EdgeS002G008082P01AtanArgument_exact q11EdgeS002G008082P01LogValue_exact q11EdgeS002G008082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082P01U = N3.frac (5072431706673859349863) (2511554252334616622500) := rfl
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
  have hInt17 : 0 < (2511554252334616622500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2511554252334616622499 rfl
  have hInt18 : (0 : Int) * 2511554252334616622500 ≤ (5072431706673859349863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5072431706673859349863 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082P01LogValue.lo = N3.frac (776094230787) (549755813888) := rfl
  have hBridge25 : q11EdgeS002G008082P01LogValue.hi = N3.frac (194023557697) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (776094230787 : Int) * (1099511627776 : Int) = (776094230787 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.lo) = N3.frac (776094230787) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (194023557697 : Int) * (274877906944 : Int) = (194023557697 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.hi) = N3.frac (194023557697) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082P01AtanValue.lo = N3.frac (821454624283) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G008082P01AtanValue.hi = N3.frac (205363656071) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((776094230787 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-323417396989 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.lo) - (1 : Rat)) = N3.frac (-323417396989) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5072431706673859349863 : Int) * (-323417396989 : Int) * (2761483104232168970837882306560000 : Int) = (-1640512658976930370103391313762507 : Int) * 2511554252334616622500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS002G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.lo) - (1 : Rat))) = N3.frac (-1640512658976930370103391313762507) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (821454624283 : Int) * (4314817350362764016934191104 : Int) = (999102420390755909066484375 : Int) * 1004621700933846649 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082P01AtanValue.lo) = N3.frac (999102420390755909066484375) (4314817350362764016934191104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2761483104232168970837882306560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1640512658976930370103391313762507 : Int) * 4314817350362764016934191104 + (999102420390755909066484375 : Int) * 2761483104232168970837882306560000) * (2761483104232168970837882306560000 : Int) = (-1001087109926846588300841313762507 : Int) * 2761483104232168970837882306560000 * 4314817350362764016934191104 := rfl
  have hBridge57 : ((q11EdgeS002G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P01AtanValue.lo)) = N3.frac (-1001087109926846588300841313762507) (2761483104232168970837882306560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((194023557697 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-80854349247 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.hi) - (1 : Rat)) = N3.frac (-80854349247) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2511554252334616622500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5072431706673859349863 : Int) * (-80854349247 : Int) * (690370776058042242709470576640000 : Int) = (-410128164742964484599179363603161 : Int) * 2511554252334616622500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS002G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.hi) - (1 : Rat))) = N3.frac (-410128164742964484599179363603161) (690370776058042242709470576640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1078704337590691004233547776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (205363656071 : Int) * (1078704337590691004233547776 : Int) = (249775605097993042272421875 : Int) * 1004621700933846649 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082P01AtanValue.hi) = N3.frac (249775605097993042272421875) (1078704337590691004233547776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1078704337590691004233547776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (690370776058042242709470576640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-410128164742964484599179363603161 : Int) * 1078704337590691004233547776 + (249775605097993042272421875 : Int) * 690370776058042242709470576640000) * (690370776058042242709470576640000 : Int) = (-250271777480248937544829363603161 : Int) * 690370776058042242709470576640000 * 1078704337590691004233547776 := rfl
  have hBridge77 : ((q11EdgeS002G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P01AtanValue.hi)) = N3.frac (-250271777480248937544829363603161) (690370776058042242709470576640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2761483104232168970837882306560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-398592667866 : Int) * 2761483104232168970837882306560000 ≤ (-1001087109926846588300841313762507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1545044960684911064183650352365568 rfl
  have hInt80 : (-1001087109926846588300841313762507 : Int) * 1099511627776 < ((-398592667866 : Int)+1) * 2761483104232168970837882306560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1216438143547257906654231954194431 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P01AtanValue.lo))) = N3.frac (-398592667866) 1099511627776 := root129_rdn_cert (-398592667866 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (690370776058042242709470576640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-398592667863 : Int)-1) * 690370776058042242709470576640000 < (-250271777480248937544829363603161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 613785824767786454474357487960063 rfl
  have hInt84 : (-250271777480248937544829363603161 : Int) * 1099511627776 ≤ (-398592667863 : Int) * 690370776058042242709470576640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76584951290255788235113088679936 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P01AtanValue.hi))) = N3.frac (-398592667863) 1099511627776 := root129_rup_cert (-398592667863 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082P01.g.lo = N3.frac (-199296333933) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-398592667866 : Int) * 549755813888 = (-199296333933 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P01AtanValue.lo))) = q11EdgeS002G008082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082P01.g.hi = N3.frac (-398592667863) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-398592667863 : Int) * 1099511627776 = (-398592667863 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082P01AtanValue.hi))) = q11EdgeS002G008082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082P01.l.lo = N3.frac (776094230787) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (776094230787 : Int) * 1099511627776 = (776094230787 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.lo) = q11EdgeS002G008082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082P01.l.hi = N3.frac (194023557697) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (194023557697 : Int) * 274877906944 = (194023557697 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082P01LogValue.hi) = q11EdgeS002G008082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082P01.a.lo = N3.frac (821454624283) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (821454624283 : Int) * 549755813888 = (821454624283 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G008082P01AtanValue.lo = q11EdgeS002G008082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082P01.a.hi = N3.frac (205363656071) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (205363656071 : Int) * 137438953472 = (205363656071 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G008082P01AtanValue.hi = q11EdgeS002G008082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082P01_exact : edge (q11EdgeS002G008082X - pinnedEdge 1) q11EdgeS002G008082Y = q11EdgeS002G008082P01 := by
  rw [q11EdgeS002G008082P01U_exact]
  exact q11EdgeS002G008082P01AtU_exact

end Li2Lean.P0.Q11Data
end
