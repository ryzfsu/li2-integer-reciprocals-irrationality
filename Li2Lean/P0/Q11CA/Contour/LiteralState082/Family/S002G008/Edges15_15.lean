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
def q11EdgeS002G008082E2U : Rat := ((1982312093260214676601 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082E2LogArgument : Rat := ((4535477781765324349994704549704563016913201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082E2AtanArgument : Rat := ((1982312093260214676601 : Rat) / 778406414850000000000)
theorem q11EdgeS002G008082E2U_exact : q11EdgeS002G008082X - 2 = q11EdgeS002G008082E2U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12028529102598681166601 : Int) * 1 - (2 : Int) * 5023108504669233245000) * (5023108504669233245000 : Int) = (1982312093260214676601 : Int) * 5023108504669233245000 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082X - (2 : Rat)) = N3.frac (1982312093260214676601) (5023108504669233245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G008082E2U = N3.frac (1982312093260214676601) (5023108504669233245000) := rfl
  have hInt9 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1982312093260214676601 : Int) * 5023108504669233245000 = (1982312093260214676601 : Int) * 5023108504669233245000 := rfl
  have hBridge12 : (q11EdgeS002G008082X - (2 : Rat)) = q11EdgeS002G008082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G008082E2LogArgument_exact : q11EdgeS002G008082E2U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082E2LogArgument := by
  have hBridge1 : q11EdgeS002G008082E2U = N3.frac (1982312093260214676601) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1982312093260214676601 : Int) * (1982312093260214676601 : Int) * (25231619049680380424685904096213230025000000 : Int) = (3929561235085694049472204549704563016913201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082E2U * q11EdgeS002G008082E2U) = N3.frac (3929561235085694049472204549704563016913201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2U ^ 2) = (q11EdgeS002G008082E2U * q11EdgeS002G008082E2U) := pow_two q11EdgeS002G008082E2U
  have hBridge8 : (q11EdgeS002G008082E2U ^ 2) = N3.frac (3929561235085694049472204549704563016913201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt10 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155681282970000000 : Int) * (155681282970000000 : Int) * (1009264761987215216987436163848529201 : Int) = (24236661867185212020900000000000000 : Int) * 1004621700933846649 * 1004621700933846649 := rfl
  have hBridge14 : (q11EdgeS002G008082Y * q11EdgeS002G008082Y) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G008082Y ^ 2) = (q11EdgeS002G008082Y * q11EdgeS002G008082Y) := pow_two q11EdgeS002G008082Y
  have hBridge16 : (q11EdgeS002G008082Y ^ 2) = N3.frac (24236661867185212020900000000000000) (1009264761987215216987436163848529201) := hBridge15.trans hBridge14
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1009264761987215216987436163848529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3929561235085694049472204549704563016913201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (4535477781765324349994704549704563016913201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082E2U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (4535477781765324349994704549704563016913201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082E2LogArgument = N3.frac (4535477781765324349994704549704563016913201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4535477781765324349994704549704563016913201 : Int) * 25231619049680380424685904096213230025000000 = (4535477781765324349994704549704563016913201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082E2U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082E2AtanArgument_exact : q11EdgeS002G008082E2U / q11EdgeS002G008082Y = q11EdgeS002G008082E2AtanArgument := by
  have hBridge1 : q11EdgeS002G008082E2U = N3.frac (1982312093260214676601) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1982312093260214676601 : Int) * 1004621700933846649 * (778406414850000000000 : Int) = (1982312093260214676601 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082E2U / q11EdgeS002G008082Y) = N3.frac (1982312093260214676601) (778406414850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082E2AtanArgument = N3.frac (1982312093260214676601) (778406414850000000000) := rfl
  have hInt10 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1982312093260214676601 : Int) * 778406414850000000000 = (1982312093260214676601 : Int) * 778406414850000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082E2U / q11EdgeS002G008082Y) = q11EdgeS002G008082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082E2LogK : Int := -2
def q11EdgeS002G008082E2LogDown : Rat := ((395282645061 : Rat) / 549755813888)
def q11EdgeS002G008082E2LogUp : Rat := ((790565290123 : Rat) / 1099511627776)
def q11EdgeS002G008082E2LogY : Rat := ((-154473168827 : Rat) / 945038458949)
theorem q11EdgeS002G008082E2LogK_exact : logRed q11EdgeS002G008082E2LogArgument = q11EdgeS002G008082E2LogK := by
  have hBridge1 : q11EdgeS002G008082E2LogArgument = N3.frac (4535477781765324349994704549704563016913201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2669277031012728544248129055148203499326801 : Int) * 4535477781765324349994704549704563016913201 + (-479812517924334246103277257264194116436822 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082E2LogArgument.num = (4535477781765324349994704549704563016913201 : Int) ∧ q11EdgeS002G008082E2LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (2669277031012728544248129055148203499326801) (-479812517924334246103277257264194116436822) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4535477781765324349994704549704563016913201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4535477781765324349994704549704563016913201 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4535477781765324349994704549704563016913201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3153952381210047553085738012026653753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4535477781765324349994704549704563016913201 : Int) * 8 * (3153952381210047553085738012026653753125000 : Int) = (4535477781765324349994704549704563016913201 : Int) * 25231619049680380424685904096213230025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G008082E2LogArgument / pow2z (-3 : Int)) = N3.frac (4535477781765324349994704549704563016913201) (3153952381210047553085738012026653753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := rfl
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := rfl
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : 0 < (3153952381210047553085738012026653753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3153952381210047553085738012026653753124999 rfl
  have hInt42 : (4 : Int) * 3153952381210047553085738012026653753125000 < (4535477781765324349994704549704563016913201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 990623820455782837641161601007074038239602 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G008082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (141 : Int) - 144 = -3 := rfl
  have he : (Nat.log2 q11EdgeS002G008082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4535477781765324349994704549704563016913201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS002G008082E2LogArgument (-3) he hBridge43
theorem q11EdgeS002G008082E2LogDown_exact : rdn (q11EdgeS002G008082E2LogArgument / pow2z q11EdgeS002G008082E2LogK) = q11EdgeS002G008082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS002G008082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G008082E2LogK]
  have hBridge9 : pow2z q11EdgeS002G008082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS002G008082E2LogArgument = N3.frac (4535477781765324349994704549704563016913201) (25231619049680380424685904096213230025000000) := rfl
  have hInt11 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4535477781765324349994704549704563016913201 : Int) * 4 * (6307904762420095106171476024053307506250000 : Int) = (4535477781765324349994704549704563016913201 : Int) * 25231619049680380424685904096213230025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082E2LogArgument / pow2z q11EdgeS002G008082E2LogK) = N3.frac (4535477781765324349994704549704563016913201) (6307904762420095106171476024053307506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (6307904762420095106171476024053307506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (790565290122 : Int) * 6307904762420095106171476024053307506250000 ≤ (4535477781765324349994704549704563016913201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6085496442001400789187083548791472150170976 rfl
  have hInt19 : (4535477781765324349994704549704563016913201 : Int) * 1099511627776 < ((790565290122 : Int)+1) * 6307904762420095106171476024053307506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222408320418694316984392475261835356079023 rfl
  have hBridge20 : (rdn (q11EdgeS002G008082E2LogArgument / pow2z q11EdgeS002G008082E2LogK)) = N3.frac (790565290122) 1099511627776 := root129_rdn_cert (790565290122 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS002G008082E2LogDown = N3.frac (395282645061) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (790565290122 : Int) * 549755813888 = (395282645061 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS002G008082E2LogArgument / pow2z q11EdgeS002G008082E2LogK)) = q11EdgeS002G008082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS002G008082E2LogUp_exact : rup (q11EdgeS002G008082E2LogArgument / pow2z q11EdgeS002G008082E2LogK) = q11EdgeS002G008082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt10 : (-(-2 : Int)).toNat = 2 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 2 = 4 := rfl
  have hBridge12 : (2 : Rat) ^ 2 = 4 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-2 : Int) = ((1 : Rat) / (4 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS002G008082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS002G008082E2LogK]
  have hBridge16 : pow2z q11EdgeS002G008082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS002G008082E2LogArgument = N3.frac (4535477781765324349994704549704563016913201) (25231619049680380424685904096213230025000000) := rfl
  have hInt18 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6307904762420095106171476024053307506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4535477781765324349994704549704563016913201 : Int) * 4 * (6307904762420095106171476024053307506250000 : Int) = (4535477781765324349994704549704563016913201 : Int) * 25231619049680380424685904096213230025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS002G008082E2LogArgument / pow2z q11EdgeS002G008082E2LogK) = N3.frac (4535477781765324349994704549704563016913201) (6307904762420095106171476024053307506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (6307904762420095106171476024053307506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((790565290123 : Int)-1) * 6307904762420095106171476024053307506250000 < (4535477781765324349994704549704563016913201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6085496442001400789187083548791472150170975 rfl
  have hInt26 : (4535477781765324349994704549704563016913201 : Int) * 1099511627776 ≤ (790565290123 : Int) * 6307904762420095106171476024053307506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222408320418694316984392475261835356079024 rfl
  have hBridge27 : (rup (q11EdgeS002G008082E2LogArgument / pow2z q11EdgeS002G008082E2LogK)) = N3.frac (790565290123) 1099511627776 := root129_rup_cert (790565290123 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS002G008082E2LogUp = N3.frac (790565290123) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (790565290123 : Int) * 1099511627776 = (790565290123 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS002G008082E2LogArgument / pow2z q11EdgeS002G008082E2LogK)) = q11EdgeS002G008082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS002G008082E2LogY_exact : logCoordinate q11EdgeS002G008082E2LogDown = q11EdgeS002G008082E2LogY := by
  have hBridge1 : q11EdgeS002G008082E2LogDown = N3.frac (395282645061) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((395282645061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-154473168827 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082E2LogDown - (1 : Rat)) = N3.frac (-154473168827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((395282645061 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (945038458949 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082E2LogDown + (1 : Rat)) = N3.frac (945038458949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-154473168827 : Int) * 549755813888 * (945038458949 : Int) = (-154473168827 : Int) * 549755813888 * (945038458949 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082E2LogDown - (1 : Rat)) / (q11EdgeS002G008082E2LogDown + (1 : Rat))) = N3.frac (-154473168827) (945038458949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082E2LogDown = ((q11EdgeS002G008082E2LogDown - (1 : Rat)) / (q11EdgeS002G008082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082E2LogDown = N3.frac (-154473168827) (945038458949) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt23 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-154473168827 : Int) * 945038458949 = (-154473168827 : Int) * 945038458949 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082E2LogDown = q11EdgeS002G008082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082E2LogH0 : Rat := ((1986604664403433655469897041107602319305342674198184896042878435465083549575499562502815549715965449929073277889715727783948 : Rat) / 1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465)
def q11EdgeS002G008082E2LogH1 : Rat := ((746824056113835083469326703433732810556719862411604171186253779098945702739838879868882565700042627 : Rat) / 2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465)
def q11EdgeS002G008082E2LogH2 : Rat := ((503283818930264409465146470684858721752227972573807746446347679198606684768 : Rat) / 2468312459946804471511188374932979075205643147013597359337993992930647120465)
def q11EdgeS002G008082E2LogH3 : Rat := ((80641548190363180933868206576098171373292260530815 : Rat) / 552753072960499934674034571257957866217411115736293)
def q11EdgeS002G008082E2LogH4 : Rat := ((10038832216806801941033972 : Rat) / 88416671200377375060275499)
def q11EdgeS002G008082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082E2LogP1 : Rat := ((23861959887454844555929 : Rat) / 893097688892700758184601)
def q11EdgeS002G008082E2LogP2 : Rat := ((569393129670504017866003135610104249209053041 : Rat) / 797623481905483311217943104268337469289193529201)
def q11EdgeS002G008082E2LogP3 : Rat := ((13586836020389941766604902077040401344957374575314254046920252030089 : Rat) / 712355688296336066814195779201436962541311153539277737182682249042033801)
def q11EdgeS002G008082E2LogP4 : Rat := ((324208536115971402929166494192150617018979692937321461869080996677509368204645591951347681 : Rat) / 636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401)
def q11EdgeS002G008082E2LogP5 : Rat := ((7736251083969764884372945357967296357462127455533423096542955546227272071435080795197207795878410119537528950649 : Rat) / 568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001)
def q11EdgeS002G008082E2LogP6 : Rat := ((184602113044965590080571887879153631902568915319434518725455032138663693064516227656240787969698016377636443138787227779070925761347921 : Rat) / 507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601)
theorem q11EdgeS002G008082E2LogH6_exact : hsum (q11EdgeS002G008082E2LogY ^ 2) 6 0 = q11EdgeS002G008082E2LogH6 := by
  have hBridge1 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt2 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge6 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge8 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082E2LogH5_exact : hsum (q11EdgeS002G008082E2LogY ^ 2) 5 1 = q11EdgeS002G008082E2LogH5 := by
  have hBridge1 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt2 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge6 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge8 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23861959887454844555929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 893097688892700758184601 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH6)) = q11EdgeS002G008082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 5 0 q11EdgeS002G008082E2LogH6 q11EdgeS002G008082E2LogH5 q11EdgeS002G008082E2LogH6_exact hBridge32
theorem q11EdgeS002G008082E2LogH4_exact : hsum (q11EdgeS002G008082E2LogY ^ 2) 4 2 = q11EdgeS002G008082E2LogH4 := by
  have hBridge1 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt2 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge6 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge8 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E2LogH4 = N3.frac (10038832216806801941033972) (88416671200377375060275499) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9824074577819708340030611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23861959887454844555929 : Int) * (1 : Int) * (9824074577819708340030611 : Int) = (23861959887454844555929 : Int) * 893097688892700758184601 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH5) = N3.frac (23861959887454844555929) (9824074577819708340030611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9824074577819708340030611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88416671200377375060275499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9824074577819708340030611 + (23861959887454844555929 : Int) * 9) * (88416671200377375060275499 : Int) = (10038832216806801941033972 : Int) * 9 * 9824074577819708340030611 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH5)) = N3.frac (10038832216806801941033972) (88416671200377375060275499) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88416671200377375060275499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88416671200377375060275499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10038832216806801941033972 : Int) * 88416671200377375060275499 = (10038832216806801941033972 : Int) * 88416671200377375060275499 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH5)) = q11EdgeS002G008082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 4 1 q11EdgeS002G008082E2LogH5 q11EdgeS002G008082E2LogH4 q11EdgeS002G008082E2LogH5_exact hBridge32
theorem q11EdgeS002G008082E2LogH3_exact : hsum (q11EdgeS002G008082E2LogY ^ 2) 3 3 = q11EdgeS002G008082E2LogH3 := by
  have hBridge1 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt2 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge6 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge8 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E2LogH3 = N3.frac (80641548190363180933868206576098171373292260530815) (552753072960499934674034571257957866217411115736293) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E2LogH4 = N3.frac (10038832216806801941033972) (88416671200377375060275499) := rfl
  have hInt19 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88416671200377375060275499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78964724708642847810576367322565409459630159390899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23861959887454844555929 : Int) * (10038832216806801941033972 : Int) * (78964724708642847810576367322565409459630159390899 : Int) = (239546211674333303327405607647537416237443019988 : Int) * 893097688892700758184601 * 88416671200377375060275499 := rfl
  have hBridge23 : ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH4) = N3.frac (239546211674333303327405607647537416237443019988) (78964724708642847810576367322565409459630159390899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78964724708642847810576367322565409459630159390899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (552753072960499934674034571257957866217411115736293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78964724708642847810576367322565409459630159390899 + (239546211674333303327405607647537416237443019988 : Int) * 7) * (552753072960499934674034571257957866217411115736293 : Int) = (80641548190363180933868206576098171373292260530815 : Int) * 7 * 78964724708642847810576367322565409459630159390899 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH4)) = N3.frac (80641548190363180933868206576098171373292260530815) (552753072960499934674034571257957866217411115736293) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (552753072960499934674034571257957866217411115736293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (552753072960499934674034571257957866217411115736293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (80641548190363180933868206576098171373292260530815 : Int) * 552753072960499934674034571257957866217411115736293 = (80641548190363180933868206576098171373292260530815 : Int) * 552753072960499934674034571257957866217411115736293 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH4)) = q11EdgeS002G008082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 3 2 q11EdgeS002G008082E2LogH4 q11EdgeS002G008082E2LogH3 q11EdgeS002G008082E2LogH4_exact hBridge32
theorem q11EdgeS002G008082E2LogH2_exact : hsum (q11EdgeS002G008082E2LogY ^ 2) 2 4 = q11EdgeS002G008082E2LogH2 := by
  have hBridge1 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt2 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge6 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge8 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E2LogH2 = N3.frac (503283818930264409465146470684858721752227972573807746446347679198606684768) (2468312459946804471511188374932979075205643147013597359337993992930647120465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E2LogH3 = N3.frac (80641548190363180933868206576098171373292260530815) (552753072960499934674034571257957866217411115736293) := rfl
  have hInt19 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (552753072960499934674034571257957866217411115736293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (493662491989360894302237674986595815041128629402719471867598798586129424093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23861959887454844555929 : Int) * (80641548190363180933868206576098171373292260530815 : Int) * (493662491989360894302237674986595815041128629402719471867598798586129424093 : Int) = (1924265388180703032581759139652581342219868634217654915749776122495452135 : Int) * 893097688892700758184601 * 552753072960499934674034571257957866217411115736293 := rfl
  have hBridge23 : ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH3) = N3.frac (1924265388180703032581759139652581342219868634217654915749776122495452135) (493662491989360894302237674986595815041128629402719471867598798586129424093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (493662491989360894302237674986595815041128629402719471867598798586129424093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2468312459946804471511188374932979075205643147013597359337993992930647120465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 493662491989360894302237674986595815041128629402719471867598798586129424093 + (1924265388180703032581759139652581342219868634217654915749776122495452135 : Int) * 5) * (2468312459946804471511188374932979075205643147013597359337993992930647120465 : Int) = (503283818930264409465146470684858721752227972573807746446347679198606684768 : Int) * 5 * 493662491989360894302237674986595815041128629402719471867598798586129424093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH3)) = N3.frac (503283818930264409465146470684858721752227972573807746446347679198606684768) (2468312459946804471511188374932979075205643147013597359337993992930647120465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2468312459946804471511188374932979075205643147013597359337993992930647120465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2468312459946804471511188374932979075205643147013597359337993992930647120465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (503283818930264409465146470684858721752227972573807746446347679198606684768 : Int) * 2468312459946804471511188374932979075205643147013597359337993992930647120465 = (503283818930264409465146470684858721752227972573807746446347679198606684768 : Int) * 2468312459946804471511188374932979075205643147013597359337993992930647120465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH3)) = q11EdgeS002G008082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 2 3 q11EdgeS002G008082E2LogH3 q11EdgeS002G008082E2LogH2 q11EdgeS002G008082E2LogH3_exact hBridge32
theorem q11EdgeS002G008082E2LogH1_exact : hsum (q11EdgeS002G008082E2LogY ^ 2) 1 5 = q11EdgeS002G008082E2LogH1 := by
  have hBridge1 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt2 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge6 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge8 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E2LogH1 = N3.frac (746824056113835083469326703433732810556719862411604171186253779098945702739838879868882565700042627) (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E2LogH2 = N3.frac (503283818930264409465146470684858721752227972573807746446347679198606684768) (2468312459946804471511188374932979075205643147013597359337993992930647120465) := rfl
  have hInt19 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2468312459946804471511188374932979075205643147013597359337993992930647120465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23861959887454844555929 : Int) * (503283818930264409465146470684858721752227972573807746446347679198606684768 : Int) * (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 : Int) = (12009338299319056494088655567203448207575354416235031297504320694301706256193099909344831848389472 : Int) * 893097688892700758184601 * 2468312459946804471511188374932979075205643147013597359337993992930647120465 := rfl
  have hBridge23 : ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH2) = N3.frac (12009338299319056494088655567203448207575354416235031297504320694301706256193099909344831848389472) (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 + (12009338299319056494088655567203448207575354416235031297504320694301706256193099909344831848389472 : Int) * 3) * (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 : Int) = (746824056113835083469326703433732810556719862411604171186253779098945702739838879868882565700042627 : Int) * 3 * 2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH2)) = N3.frac (746824056113835083469326703433732810556719862411604171186253779098945702739838879868882565700042627) (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (746824056113835083469326703433732810556719862411604171186253779098945702739838879868882565700042627 : Int) * 2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 = (746824056113835083469326703433732810556719862411604171186253779098945702739838879868882565700042627 : Int) * 2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH2)) = q11EdgeS002G008082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 1 4 q11EdgeS002G008082E2LogH2 q11EdgeS002G008082E2LogH1 q11EdgeS002G008082E2LogH2_exact hBridge32
theorem q11EdgeS002G008082E2LogH0_exact : hsum (q11EdgeS002G008082E2LogY ^ 2) 0 6 = q11EdgeS002G008082E2LogH0 := by
  have hBridge1 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt2 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge6 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge8 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E2LogH0 = N3.frac (1986604664403433655469897041107602319305342674198184896042878435465083549575499562502815549715965449929073277889715727783948) (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E2LogH1 = N3.frac (746824056113835083469326703433732810556719862411604171186253779098945702739838879868882565700042627) (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465) := rfl
  have hInt19 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (23861959887454844555929 : Int) * (746824056113835083469326703433732810556719862411604171186253779098945702739838879868882565700042627 : Int) * (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 : Int) = (17820685669974658723638562488247424041296157174858366145253728960920937060072419368189072456179029908005389204694185585483 : Int) * 893097688892700758184601 * 2204444153443548080925714143599588087047433523986107419666248375213931989450937339878613201554959465 := rfl
  have hBridge23 : ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH1) = N3.frac (17820685669974658723638562488247424041296157174858366145253728960920937060072419368189072456179029908005389204694185585483) (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 + (17820685669974658723638562488247424041296157174858366145253728960920937060072419368189072456179029908005389204694185585483 : Int) * 1) * (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 : Int) = (1986604664403433655469897041107602319305342674198184896042878435465083549575499562502815549715965449929073277889715727783948 : Int) * 1 * 1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH1)) = N3.frac (1986604664403433655469897041107602319305342674198184896042878435465083549575499562502815549715965449929073277889715727783948) (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1986604664403433655469897041107602319305342674198184896042878435465083549575499562502815549715965449929073277889715727783948 : Int) * 1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 = (1986604664403433655469897041107602319305342674198184896042878435465083549575499562502815549715965449929073277889715727783948 : Int) * 1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082E2LogY ^ 2) * q11EdgeS002G008082E2LogH1)) = q11EdgeS002G008082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 0 5 q11EdgeS002G008082E2LogH1 q11EdgeS002G008082E2LogH0 q11EdgeS002G008082E2LogH1_exact hBridge32
theorem q11EdgeS002G008082E2LogP0_exact : (q11EdgeS002G008082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082E2LogP0 := by
  have hBridge1 : q11EdgeS002G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082E2LogP1_exact : (q11EdgeS002G008082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082E2LogP1 := by
  have hBridge1 : q11EdgeS002G008082E2LogP1 = N3.frac (23861959887454844555929) (893097688892700758184601) := rfl
  have hBridge2 : q11EdgeS002G008082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt4 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge8 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge10 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (23861959887454844555929 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 1 * 893097688892700758184601 := rfl
  have hBridge15 : (q11EdgeS002G008082E2LogP0 * (q11EdgeS002G008082E2LogY ^ 2)) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23861959887454844555929 : Int) * 893097688892700758184601 = (23861959887454844555929 : Int) * 893097688892700758184601 := rfl
  have hBridge19 : (q11EdgeS002G008082E2LogP0 * (q11EdgeS002G008082E2LogY ^ 2)) = q11EdgeS002G008082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 0 q11EdgeS002G008082E2LogP0 q11EdgeS002G008082E2LogP1 q11EdgeS002G008082E2LogP0_exact hBridge19
theorem q11EdgeS002G008082E2LogP2_exact : (q11EdgeS002G008082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082E2LogP2 := by
  have hBridge1 : q11EdgeS002G008082E2LogP2 = N3.frac (569393129670504017866003135610104249209053041) (797623481905483311217943104268337469289193529201) := rfl
  have hBridge2 : q11EdgeS002G008082E2LogP1 = N3.frac (23861959887454844555929) (893097688892700758184601) := rfl
  have hBridge3 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt4 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge8 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge10 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge9.trans hBridge8
  have hInt11 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (797623481905483311217943104268337469289193529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23861959887454844555929 : Int) * (23861959887454844555929 : Int) * (797623481905483311217943104268337469289193529201 : Int) = (569393129670504017866003135610104249209053041 : Int) * 893097688892700758184601 * 893097688892700758184601 := rfl
  have hBridge15 : (q11EdgeS002G008082E2LogP1 * (q11EdgeS002G008082E2LogY ^ 2)) = N3.frac (569393129670504017866003135610104249209053041) (797623481905483311217943104268337469289193529201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (797623481905483311217943104268337469289193529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (797623481905483311217943104268337469289193529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (569393129670504017866003135610104249209053041 : Int) * 797623481905483311217943104268337469289193529201 = (569393129670504017866003135610104249209053041 : Int) * 797623481905483311217943104268337469289193529201 := rfl
  have hBridge19 : (q11EdgeS002G008082E2LogP1 * (q11EdgeS002G008082E2LogY ^ 2)) = q11EdgeS002G008082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 1 q11EdgeS002G008082E2LogP1 q11EdgeS002G008082E2LogP2 q11EdgeS002G008082E2LogP1_exact hBridge19
theorem q11EdgeS002G008082E2LogP3_exact : (q11EdgeS002G008082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082E2LogP3 := by
  have hBridge1 : q11EdgeS002G008082E2LogP3 = N3.frac (13586836020389941766604902077040401344957374575314254046920252030089) (712355688296336066814195779201436962541311153539277737182682249042033801) := rfl
  have hBridge2 : q11EdgeS002G008082E2LogP2 = N3.frac (569393129670504017866003135610104249209053041) (797623481905483311217943104268337469289193529201) := rfl
  have hBridge3 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt4 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge8 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge10 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge9.trans hBridge8
  have hInt11 : (797623481905483311217943104268337469289193529201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (712355688296336066814195779201436962541311153539277737182682249042033801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (569393129670504017866003135610104249209053041 : Int) * (23861959887454844555929 : Int) * (712355688296336066814195779201436962541311153539277737182682249042033801 : Int) = (13586836020389941766604902077040401344957374575314254046920252030089 : Int) * 797623481905483311217943104268337469289193529201 * 893097688892700758184601 := rfl
  have hBridge15 : (q11EdgeS002G008082E2LogP2 * (q11EdgeS002G008082E2LogY ^ 2)) = N3.frac (13586836020389941766604902077040401344957374575314254046920252030089) (712355688296336066814195779201436962541311153539277737182682249042033801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (712355688296336066814195779201436962541311153539277737182682249042033801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (712355688296336066814195779201436962541311153539277737182682249042033801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13586836020389941766604902077040401344957374575314254046920252030089 : Int) * 712355688296336066814195779201436962541311153539277737182682249042033801 = (13586836020389941766604902077040401344957374575314254046920252030089 : Int) * 712355688296336066814195779201436962541311153539277737182682249042033801 := rfl
  have hBridge19 : (q11EdgeS002G008082E2LogP2 * (q11EdgeS002G008082E2LogY ^ 2)) = q11EdgeS002G008082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 2 q11EdgeS002G008082E2LogP2 q11EdgeS002G008082E2LogP3 q11EdgeS002G008082E2LogP2_exact hBridge19
theorem q11EdgeS002G008082E2LogP4_exact : (q11EdgeS002G008082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082E2LogP4 := by
  have hBridge1 : q11EdgeS002G008082E2LogP4 = N3.frac (324208536115971402929166494192150617018979692937321461869080996677509368204645591951347681) (636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401) := rfl
  have hBridge2 : q11EdgeS002G008082E2LogP3 = N3.frac (13586836020389941766604902077040401344957374575314254046920252030089) (712355688296336066814195779201436962541311153539277737182682249042033801) := rfl
  have hBridge3 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt4 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge8 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge10 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge9.trans hBridge8
  have hInt11 : (712355688296336066814195779201436962541311153539277737182682249042033801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13586836020389941766604902077040401344957374575314254046920252030089 : Int) * (23861959887454844555929 : Int) * (636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401 : Int) = (324208536115971402929166494192150617018979692937321461869080996677509368204645591951347681 : Int) * 712355688296336066814195779201436962541311153539277737182682249042033801 * 893097688892700758184601 := rfl
  have hBridge15 : (q11EdgeS002G008082E2LogP3 * (q11EdgeS002G008082E2LogY ^ 2)) = N3.frac (324208536115971402929166494192150617018979692937321461869080996677509368204645591951347681) (636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (324208536115971402929166494192150617018979692937321461869080996677509368204645591951347681 : Int) * 636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401 = (324208536115971402929166494192150617018979692937321461869080996677509368204645591951347681 : Int) * 636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401 := rfl
  have hBridge19 : (q11EdgeS002G008082E2LogP3 * (q11EdgeS002G008082E2LogY ^ 2)) = q11EdgeS002G008082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 3 q11EdgeS002G008082E2LogP3 q11EdgeS002G008082E2LogP4 q11EdgeS002G008082E2LogP3_exact hBridge19
theorem q11EdgeS002G008082E2LogP5_exact : (q11EdgeS002G008082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082E2LogP5 := by
  have hBridge1 : q11EdgeS002G008082E2LogP5 = N3.frac (7736251083969764884372945357967296357462127455533423096542955546227272071435080795197207795878410119537528950649) (568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001) := rfl
  have hBridge2 : q11EdgeS002G008082E2LogP4 = N3.frac (324208536115971402929166494192150617018979692937321461869080996677509368204645591951347681) (636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401) := rfl
  have hBridge3 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt4 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge8 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge10 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge9.trans hBridge8
  have hInt11 : (636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (324208536115971402929166494192150617018979692937321461869080996677509368204645591951347681 : Int) * (23861959887454844555929 : Int) * (568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001 : Int) = (7736251083969764884372945357967296357462127455533423096542955546227272071435080795197207795878410119537528950649 : Int) * 636203218887026863182024283867124989046878361900752502068181349268090040245580761869729639698401 * 893097688892700758184601 := rfl
  have hBridge15 : (q11EdgeS002G008082E2LogP4 * (q11EdgeS002G008082E2LogY ^ 2)) = N3.frac (7736251083969764884372945357967296357462127455533423096542955546227272071435080795197207795878410119537528950649) (568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7736251083969764884372945357967296357462127455533423096542955546227272071435080795197207795878410119537528950649 : Int) * 568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001 = (7736251083969764884372945357967296357462127455533423096542955546227272071435080795197207795878410119537528950649 : Int) * 568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001 := rfl
  have hBridge19 : (q11EdgeS002G008082E2LogP4 * (q11EdgeS002G008082E2LogY ^ 2)) = q11EdgeS002G008082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 4 q11EdgeS002G008082E2LogP4 q11EdgeS002G008082E2LogP5 q11EdgeS002G008082E2LogP4_exact hBridge19
theorem q11EdgeS002G008082E2LogP6_exact : (q11EdgeS002G008082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082E2LogP6 := by
  have hBridge1 : q11EdgeS002G008082E2LogP6 = N3.frac (184602113044965590080571887879153631902568915319434518725455032138663693064516227656240787969698016377636443138787227779070925761347921) (507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601) := rfl
  have hBridge2 : q11EdgeS002G008082E2LogP5 = N3.frac (7736251083969764884372945357967296357462127455533423096542955546227272071435080795197207795878410119537528950649) (568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001) := rfl
  have hBridge3 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hInt4 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge8 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge10 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge9.trans hBridge8
  have hInt11 : (568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7736251083969764884372945357967296357462127455533423096542955546227272071435080795197207795878410119537528950649 : Int) * (23861959887454844555929 : Int) * (507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601 : Int) = (184602113044965590080571887879153631902568915319434518725455032138663693064516227656240787969698016377636443138787227779070925761347921 : Int) * 568191624454100720561690758620304443077646902459834496362950853247954577926530200038853240190414551232631425305922523001 * 893097688892700758184601 := rfl
  have hBridge15 : (q11EdgeS002G008082E2LogP5 * (q11EdgeS002G008082E2LogY ^ 2)) = N3.frac (184602113044965590080571887879153631902568915319434518725455032138663693064516227656240787969698016377636443138787227779070925761347921) (507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184602113044965590080571887879153631902568915319434518725455032138663693064516227656240787969698016377636443138787227779070925761347921 : Int) * 507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601 = (184602113044965590080571887879153631902568915319434518725455032138663693064516227656240787969698016377636443138787227779070925761347921 : Int) * 507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601 := rfl
  have hBridge19 : (q11EdgeS002G008082E2LogP5 * (q11EdgeS002G008082E2LogY ^ 2)) = q11EdgeS002G008082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2LogY ^ 2) 5 q11EdgeS002G008082E2LogP5 q11EdgeS002G008082E2LogP6 q11EdgeS002G008082E2LogP5_exact hBridge19
def q11EdgeS002G008082E2LogPositive : QI := ⟨((-1886946121457 : Rat) / 1099511627776), ((-943473060593 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082E2LogPositive_exact : logPos q11EdgeS002G008082E2LogArgument q11EdgeS002G008082E2LogK = q11EdgeS002G008082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082E2LogArgument q11EdgeS002G008082E2LogK q11EdgeS002G008082E2LogDown q11EdgeS002G008082E2LogUp q11EdgeS002G008082E2LogY q11EdgeS002G008082E2LogH0 q11EdgeS002G008082E2LogP6 q11EdgeS002G008082E2LogPositive
    q11EdgeS002G008082E2LogDown_exact q11EdgeS002G008082E2LogUp_exact q11EdgeS002G008082E2LogY_exact q11EdgeS002G008082E2LogH0_exact q11EdgeS002G008082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E2LogDown = N3.frac (395282645061) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G008082E2LogUp = N3.frac (790565290123) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G008082E2LogY = N3.frac (-154473168827) (945038458949) := rfl
  have hBridge7 : q11EdgeS002G008082E2LogH0 = N3.frac (1986604664403433655469897041107602319305342674198184896042878435465083549575499562502815549715965449929073277889715727783948) (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465) := rfl
  have hBridge8 : q11EdgeS002G008082E2LogP6 = N3.frac (184602113044965590080571887879153631902568915319434518725455032138663693064516227656240787969698016377636443138787227779070925761347921) (507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (395282645061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395282645060 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (945038458949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 945038458948 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-154473168827 : Int) * 1 < (0 : Int) * 945038458949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 154473168826 rfl
  have hBridge16 : q11EdgeS002G008082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082E2LogY) = N3.frac (154473168827) (945038458949) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-154473168827) (945038458949))
  have hInt18 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-154473168827 : Int) * (1986604664403433655469897041107602319305342674198184896042878435465083549575499562502815549715965449929073277889715727783948 : Int) * (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 : Int) = (-306877117716897284299895157647322412143230960274503872303393004792635475417236568101362065074115142844192751631112343905006973984588996 : Int) * 945038458949 * 1968783978733458996746258478619354895264046517023326529897624706504162612515427143134626477259786420021067888685021542198465 := rfl
  have hBridge22 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0) = N3.frac (-306877117716897284299895157647322412143230960274503872303393004792635475417236568101362065074115142844192751631112343905006973984588996) (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-306877117716897284299895157647322412143230960274503872303393004792635475417236568101362065074115142844192751631112343905006973984588996 : Int) * (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 : Int) = (-613754235433794568599790315294644824286461920549007744606786009585270950834473136202724130148230285688385503262224687810013947969177992 : Int) * 1 * 1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) = N3.frac (-613754235433794568599790315294644824286461920549007744606786009585270950834473136202724130148230285688385503262224687810013947969177992) (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (479560358200268919684504509117178017567992919172363446187604076927676074613863814908047649488963009884366479081535513772430001421799527873504477341074971349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (154473168827 : Int) * (184602113044965590080571887879153631902568915319434518725455032138663693064516227656240787969698016377636443138787227779070925761347921 : Int) * (479560358200268919684504509117178017567992919172363446187604076927676074613863814908047649488963009884366479081535513772430001421799527873504477341074971349 : Int) = (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667 : Int) * 945038458949 * 507450626648146709597095869414378941067123539325489764743218831192117901949492859641886579909759233893532157308854722276632333603163738426507601 := rfl
  have hBridge32 : ((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) = N3.frac (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667) (479560358200268919684504509117178017567992919172363446187604076927676074613863814908047649488963009884366479081535513772430001421799527873504477341074971349) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (945038458949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-154473168827 : Int) * (-154473168827 : Int) * (893097688892700758184601 : Int) = (23861959887454844555929 : Int) * 945038458949 * 945038458949 := rfl
  have hBridge37 : (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) = N3.frac (23861959887454844555929) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082E2LogY ^ 2) = (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogY) := pow_two q11EdgeS002G008082E2LogY
  have hBridge39 : (q11EdgeS002G008082E2LogY ^ 2) = N3.frac (23861959887454844555929) (893097688892700758184601) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 893097688892700758184601 - (23861959887454844555929 : Int) * 1) * (893097688892700758184601 : Int) = (869235729005245913628672 : Int) * 1 * 893097688892700758184601 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2)) = N3.frac (869235729005245913628672) (893097688892700758184601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (479560358200268919684504509117178017567992919172363446187604076927676074613863814908047649488963009884366479081535513772430001421799527873504477341074971349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (893097688892700758184601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (466747370132663341323932737796381437792657354970592243302782676116801458919270530215081408506296141046896061923842815672749508881312252445211595649453129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (869235729005245913628672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667 : Int) * 893097688892700758184601 * (466747370132663341323932737796381437792657354970592243302782676116801458919270530215081408506296141046896061923842815672749508881312252445211595649453129728 : Int) = (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667 : Int) * 479560358200268919684504509117178017567992919172363446187604076927676074613863814908047649488963009884366479081535513772430001421799527873504477341074971349 * (869235729005245913628672 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))) = N3.frac (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667) (466747370132663341323932737796381437792657354970592243302782676116801458919270530215081408506296141046896061923842815672749508881312252445211595649453129728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (466747370132663341323932737796381437792657354970592243302782676116801458919270530215081408506296141046896061923842815672749508881312252445211595649453129728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667 : Int) * (233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864 : Int) = (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667 : Int) * 1 * 466747370132663341323932737796381437792657354970592243302782676116801458919270530215081408506296141046896061923842815672749508881312252445211595649453129728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2)))) = N3.frac (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667) (233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS002G008082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS002G008082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS002G008082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS002G008082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((790565290123 : Int) * 549755813888 - (395282645061 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G008082E2LogUp - q11EdgeS002G008082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (790565290122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (395282645061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (790565290122 : Int) = (1 : Int) * 1099511627776 * (395282645061 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082E2LogUp - q11EdgeS002G008082E2LogDown) / q11EdgeS002G008082E2LogDown) = N3.frac (1) (790565290122) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-613754235433794568599790315294644824286461920549007744606786009585270950834473136202724130148230285688385503262224687810013947969177992 : Int) * 233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864 - (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667 : Int) * 1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285) * (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) = (-88916185077494690544118799515898408136232820042772688567627681138724457462532693964799121783295376651841925990681040333977280933991844121986910973905780191489 : Int) * 1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 * 233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) = N3.frac (-88916185077494690544118799515898408136232820042772688567627681138724457462532693964799121783295376651841925990681040333977280933991844121986910973905780191489) (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-88916185077494690544118799515898408136232820042772688567627681138724457462532693964799121783295376651841925990681040333977280933991844121986910973905780191489 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920) * (25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 : Int) = (-44115746057806907596234547143696387433952917232299832666382725255936802039694503573876657134304400892885592644415573397452377923353027737139075377024864362233299951970924337 : Int) * 269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) + ((q11EdgeS002G008082E2LogK : Rat) * L2.hi)) = N3.frac (-44115746057806907596234547143696387433952917232299832666382725255936802039694503573876657134304400892885592644415573397452377923353027737139075377024864362233299951970924337) (25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-613754235433794568599790315294644824286461920549007744606786009585270950834473136202724130148230285688385503262224687810013947969177992 : Int) * 233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864 + (28516073374215908638921857769066613954755741271141275045248708041952507532930324237823649760206672244109645268205665228747727372339880911718458667 : Int) * 1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285) * (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) = (-88916185011622561049680050559988916689688941807286926231291335784199941885622401563730072793922745705764513106787759764422194255584593891881786067836140670719 : Int) * 1860576577265748879109363717816060415384853818893575398500079027370242252385281087836433051310321150705587637636201832298104737113313285 * 233373685066331670661966368898190718896328677485296121651391338058400729459635265107540704253148070523448030961921407836374754440656126222605797824726564864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) = N3.frac (-88916185011622561049680050559988916689688941807286926231291335784199941885622401563730072793922745705764513106787759764422194255584593891881786067836140670719) (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (790565290122 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-88916185011622561049680050559988916689688941807286926231291335784199941885622401563730072793922745705764513106787759764422194255584593891881786067836140670719 : Int) * 790565290122 + (1 : Int) * 269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920) * (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) = (-88916185011281606786168156862422052699272346520774366341973421619247706925580985911139473955991021616050536817100822752022860469328566740151253459610974703359 : Int) * 269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 * 790565290122 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) + ((q11EdgeS002G008082E2LogUp - q11EdgeS002G008082E2LogDown) / q11EdgeS002G008082E2LogDown)) = N3.frac (-88916185011281606786168156862422052699272346520774366341973421619247706925580985911139473955991021616050536817100822752022860469328566740151253459610974703359) (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-88916185011281606786168156862422052699272346520774366341973421619247706925580985911139473955991021616050536817100822752022860469328566740151253459610974703359 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920) * (25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 : Int) = (-44115746051492335857181799811506867399526264721260752734522299424669656446245252203964075355553398342933103916807370498963037578334133938889097960313751277468416968479492303 : Int) * 269546606251613079614571156077410280325259622495517020507356995457452842525878731199209513412386021454582475761019226051012841378957825787109696487559182417920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) + ((q11EdgeS002G008082E2LogUp - q11EdgeS002G008082E2LogDown) / q11EdgeS002G008082E2LogDown)) + ((q11EdgeS002G008082E2LogK : Rat) * L2.lo)) = N3.frac (-44115746051492335857181799811506867399526264721260752734522299424669656446245252203964075355553398342933103916807370498963037578334133938889097960313751277468416968479492303) (25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1886946121457 : Int) * 25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 ≤ (-44115746057806907596234547143696387433952917232299832666382725255936802039694503573876657134304400892885592644415573397452377923353027737139075377024864362233299951970924337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16715074780309339433369837440002376917853275446754904420780611142861531144307007199287954897601408755619440052072734197589666103715795291691858042138415136386362801796415488 rfl
  have hInt115 : (-44115746057806907596234547143696387433952917232299832666382725255936802039694503573876657134304400892885592644415573397452377923353027737139075377024864362233299951970924337 : Int) * 1099511627776 < ((-1886946121457 : Int)+1) * 25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8990892765353834205409913009884925511847539992041808502970933376319991465964325655861267801791484220624768833217337866906645215536011519365203771936976863613637198203584511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) + ((q11EdgeS002G008082E2LogK : Rat) * L2.hi))) = N3.frac (-1886946121457) 1099511627776 := root129_rdn_cert (-1886946121457 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1886946121186 : Int)-1) * 25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 < (-44115746051492335857181799811506867399526264721260752734522299424669656446245252203964075355553398342933103916807370498963037578334133938889097960313751277468416968479492303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19048888965465784503377791151042982189929692000874384780920759126422322552227838686230127951707937524469281111849170919778983494431965909560580420431730557214134254406991871 rfl
  have hInt119 : (-44115746051492335857181799811506867399526264721260752734522299424669656446245252203964075355553398342933103916807370498963037578334133938889097960313751277468416968479492303 : Int) * 1099511627776 ≤ (-1886946121186 : Int) * 25705967545663173638779750449887302429700815438796712923751544519181522610271332855149222699392892976244208885290072064496311319251806811057061814075392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6657078580197389135401959298844320239771123437922328142830785392759200058043494168919094747684955451774927773440901144717327824819840901496481393643661442785865745593008128 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) + ((q11EdgeS002G008082E2LogUp - q11EdgeS002G008082E2LogDown) / q11EdgeS002G008082E2LogDown)) + ((q11EdgeS002G008082E2LogK : Rat) * L2.lo))) = N3.frac (-1886946121186) 1099511627776 := root129_rup_cert (-1886946121186 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082E2LogPositive.lo = N3.frac (-1886946121457) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G008082E2LogPositive.hi = N3.frac (-943473060593) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1886946121457 : Int) * 1099511627776 = (-1886946121457 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) + ((q11EdgeS002G008082E2LogK : Rat) * L2.hi))) = q11EdgeS002G008082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1886946121186 : Int) * 549755813888 = (-943473060593 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082E2LogY * q11EdgeS002G008082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E2LogY) * q11EdgeS002G008082E2LogP6) / ((1 : Rat) - (q11EdgeS002G008082E2LogY ^ 2))))) + ((q11EdgeS002G008082E2LogUp - q11EdgeS002G008082E2LogDown) / q11EdgeS002G008082E2LogDown)) + ((q11EdgeS002G008082E2LogK : Rat) * L2.lo))) = q11EdgeS002G008082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082E2LogValue : QI := ⟨((-1886946121457 : Rat) / 1099511627776), ((-943473060593 : Rat) / 549755813888)⟩
theorem q11EdgeS002G008082E2LogValue_exact : logI q11EdgeS002G008082E2LogArgument = q11EdgeS002G008082E2LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082E2LogArgument q11EdgeS002G008082E2LogK q11EdgeS002G008082E2LogPositive q11EdgeS002G008082E2LogValue q11EdgeS002G008082E2LogK_exact q11EdgeS002G008082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E2LogArgument = N3.frac (4535477781765324349994704549704563016913201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (4535477781765324349994704549704563016913201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4535477781765324349994704549704563016913200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082E2LogPositive.lo = N3.frac (-1886946121457) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G008082E2LogPositive.hi = N3.frac (-943473060593) (549755813888) := rfl
  have hBridge11 : q11EdgeS002G008082E2LogValue.lo = N3.frac (-1886946121457) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G008082E2LogValue.hi = N3.frac (-943473060593) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1886946121457 : Int) * 1099511627776 = (-1886946121457 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G008082E2LogPositive.lo = q11EdgeS002G008082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-943473060593 : Int) * 549755813888 = (-943473060593 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS002G008082E2LogPositive.hi = q11EdgeS002G008082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082E2AtanMagnitude : Rat := ((1982312093260214676601 : Rat) / 778406414850000000000)
def q11EdgeS002G008082E2AtanReduced : Rat := ((778406414850000000000 : Rat) / 1982312093260214676601)
def q11EdgeS002G008082E2AtanRatio : Rat := ((-425499263560214676601 : Rat) / 4743030601370429353202)
def q11EdgeS002G008082E2AtanDown : Rat := ((-98637649051 : Rat) / 1099511627776)
def q11EdgeS002G008082E2AtanUp : Rat := ((-49318824525 : Rat) / 549755813888)
def q11EdgeS002G008082E2AtanIndex : Nat := 2
theorem q11EdgeS002G008082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082E2AtanArgument = q11EdgeS002G008082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082E2AtanArgument = N3.frac (1982312093260214676601) (778406414850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (0 : Int) * 778406414850000000000 ≤ (1982312093260214676601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1982312093260214676601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082E2AtanMagnitude = N3.frac (1982312093260214676601) (778406414850000000000) := rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1982312093260214676601 : Int) * 778406414850000000000 = (1982312093260214676601 : Int) * 778406414850000000000 := rfl
  have hBridge11 : q11EdgeS002G008082E2AtanArgument = q11EdgeS002G008082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082E2AtanMagnitude = q11EdgeS002G008082E2AtanReduced := by
  have hBridge1 : q11EdgeS002G008082E2AtanMagnitude = N3.frac (1982312093260214676601) (778406414850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (1 : Int) * 778406414850000000000 < (1982312093260214676601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203905678410214676600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 778406414850000000000 * (1982312093260214676601 : Int) = (778406414850000000000 : Int) * 1 * (1982312093260214676601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082E2AtanMagnitude) = N3.frac (778406414850000000000) (1982312093260214676601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082E2AtanReduced = N3.frac (778406414850000000000) (1982312093260214676601) := rfl
  have hInt14 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (778406414850000000000 : Int) * 1982312093260214676601 = (778406414850000000000 : Int) * 1982312093260214676601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082E2AtanMagnitude) = q11EdgeS002G008082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082E2AtanIndex_exact : atIdx q11EdgeS002G008082E2AtanReduced = q11EdgeS002G008082E2AtanIndex := by
  have hBridge1 : q11EdgeS002G008082E2AtanReduced = N3.frac (778406414850000000000) (1982312093260214676601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1982312093260214676601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1982312093260214676600 rfl
  have hInt12 : (1 : Int) * 1982312093260214676601 ≤ (778406414850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4244939225539785323399 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS002G008082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (1982312093260214676601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1982312093260214676600 rfl
  have hInt24 : (3 : Int) * 1982312093260214676601 ≤ (778406414850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 280315039019355970197 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS002G008082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (1982312093260214676601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1982312093260214676600 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (778406414850000000000 : Int) * 8 < (5 : Int) * 1982312093260214676601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3684309147501073383004 rfl
  have hBridge37 : q11EdgeS002G008082E2AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS002G008082E2AtanIndex]
theorem q11EdgeS002G008082E2AtanRatio_exact : (q11EdgeS002G008082E2AtanReduced - (q11EdgeS002G008082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082E2AtanReduced * ((q11EdgeS002G008082E2AtanIndex : Rat) / 4)) = q11EdgeS002G008082E2AtanRatio := by
  have hBridge1 : q11EdgeS002G008082E2AtanReduced = N3.frac (778406414850000000000) (1982312093260214676601) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS002G008082E2AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS002G008082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS002G008082E2AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3964624186520429353202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((778406414850000000000 : Int) * 2 - (1 : Int) * 1982312093260214676601) * (3964624186520429353202 : Int) = (-425499263560214676601 : Int) * 1982312093260214676601 * 2 := rfl
  have hBridge16 : (q11EdgeS002G008082E2AtanReduced - ((q11EdgeS002G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-425499263560214676601) (3964624186520429353202) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778406414850000000000 : Int) * (1 : Int) * (1982312093260214676601 : Int) = (389203207425000000000 : Int) * 1982312093260214676601 * 2 := rfl
  have hBridge22 : (q11EdgeS002G008082E2AtanReduced * ((q11EdgeS002G008082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (389203207425000000000) (1982312093260214676601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1982312093260214676601 + (389203207425000000000 : Int) * 1) * (1982312093260214676601 : Int) = (2371515300685214676601 : Int) * 1 * 1982312093260214676601 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082E2AtanReduced * ((q11EdgeS002G008082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2371515300685214676601) (1982312093260214676601) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3964624186520429353202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1982312093260214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4743030601370429353202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2371515300685214676601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-425499263560214676601 : Int) * 1982312093260214676601 * (4743030601370429353202 : Int) = (-425499263560214676601 : Int) * 3964624186520429353202 * (2371515300685214676601 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082E2AtanReduced - ((q11EdgeS002G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082E2AtanReduced * ((q11EdgeS002G008082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-425499263560214676601) (4743030601370429353202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082E2AtanRatio = N3.frac (-425499263560214676601) (4743030601370429353202) := rfl
  have hInt35 : (4743030601370429353202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4743030601370429353202 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-425499263560214676601 : Int) * 4743030601370429353202 = (-425499263560214676601 : Int) * 4743030601370429353202 := rfl
  have hBridge38 : ((q11EdgeS002G008082E2AtanReduced - ((q11EdgeS002G008082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082E2AtanReduced * ((q11EdgeS002G008082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082E2AtanDown_exact : rdn q11EdgeS002G008082E2AtanRatio = q11EdgeS002G008082E2AtanDown := by
  have hBridge1 : q11EdgeS002G008082E2AtanRatio = N3.frac (-425499263560214676601) (4743030601370429353202) := rfl
  have hInt2 : 0 < (4743030601370429353202 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-98637649051 : Int) * 4743030601370429353202 ≤ (-425499263560214676601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1549010128756870241926 rfl
  have hInt4 : (-425499263560214676601 : Int) * 1099511627776 < ((-98637649051 : Int)+1) * 4743030601370429353202 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3194020472613559111275 rfl
  have hBridge5 : (rdn q11EdgeS002G008082E2AtanRatio) = N3.frac (-98637649051) 1099511627776 := root129_rdn_cert (-98637649051 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98637649051 : Int) * 1099511627776 = (-98637649051 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082E2AtanRatio) = q11EdgeS002G008082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082E2AtanUp_exact : rup q11EdgeS002G008082E2AtanRatio = q11EdgeS002G008082E2AtanUp := by
  have hBridge1 : q11EdgeS002G008082E2AtanRatio = N3.frac (-425499263560214676601) (4743030601370429353202) := rfl
  have hInt2 : 0 < (4743030601370429353202 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-98637649050 : Int)-1) * 4743030601370429353202 < (-425499263560214676601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549010128756870241925 rfl
  have hInt4 : (-425499263560214676601 : Int) * 1099511627776 ≤ (-98637649050 : Int) * 4743030601370429353202 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3194020472613559111276 rfl
  have hBridge5 : (rup q11EdgeS002G008082E2AtanRatio) = N3.frac (-98637649050) 1099511627776 := root129_rup_cert (-98637649050 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082E2AtanUp = N3.frac (-49318824525) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98637649050 : Int) * 549755813888 = (-49318824525 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082E2AtanRatio) = q11EdgeS002G008082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082E2AtanH0 : Rat := ((8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G008082E2AtanH1 : Rat := ((2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G008082E2AtanH2 : Rat := ((1217430125353936998444480273342231077599654411995824777615331779358586882093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G008082E2AtanH3 : Rat := ((143788943595438190845262779948229805829213435603535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G008082E2AtanH4 : Rat := ((13210619543468146750962527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082E2AtanP1 : Rat := ((9729385810308241200601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082E2AtanP2 : Rat := ((94660948245827351226464478381367945922761201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082E2AtanP3 : Rat := ((920992886653275427069972540063342182110512249827926965409260681801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082E2AtanP4 : Rat := ((8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082E2AtanP5 : Rat := ((87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082E2AtanP6 : Rat := ((848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082E2AtanH6_exact : hsum (-q11EdgeS002G008082E2AtanDown ^ 2) 6 0 = q11EdgeS002G008082E2AtanH6 := by
  have hBridge1 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge8 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (-9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082E2AtanH5_exact : hsum (-q11EdgeS002G008082E2AtanDown ^ 2) 5 1 = q11EdgeS002G008082E2AtanH5 := by
  have hBridge1 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge8 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (-9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9729385810308241200601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH6)) = q11EdgeS002G008082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E2AtanDown ^ 2) 5 0 q11EdgeS002G008082E2AtanH6 q11EdgeS002G008082E2AtanH5 q11EdgeS002G008082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ffb41a90155f0baf : q11EdgeS002G008082E2AtanH4 = N3.frac (13210619543468146750962527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanH4_exact : hsum (-q11EdgeS002G008082E2AtanDown ^ 2) 4 2 = q11EdgeS002G008082E2AtanH4 := by
  have hBridge1 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge8 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (-9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E2AtanH4 = N3.frac (13210619543468146750962527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ffb41a90155f0baf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9729385810308241200601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9729385810308241200601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH5) = N3.frac (-9729385810308241200601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9729385810308241200601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13210619543468146750962527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH5)) = N3.frac (13210619543468146750962527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13210619543468146750962527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13210619543468146750962527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH5)) = q11EdgeS002G008082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E2AtanDown ^ 2) 4 1 q11EdgeS002G008082E2AtanH5 q11EdgeS002G008082E2AtanH4 q11EdgeS002G008082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dbe554ecc6990731 : q11EdgeS002G008082E2AtanH3 = N3.frac (143788943595438190845262779948229805829213435603535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanH3_exact : hsum (-q11EdgeS002G008082E2AtanDown ^ 2) 3 3 = q11EdgeS002G008082E2AtanH3 := by
  have hBridge1 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge8 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (-9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E2AtanH3 = N3.frac (143788943595438190845262779948229805829213435603535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbe554ecc6990731
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E2AtanH4 = N3.frac (13210619543468146750962527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ffb41a90155f0baf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9729385810308241200601 : Int) * (13210619543468146750962527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-128531214331599722414574070097459016674840878727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH4) = N3.frac (-128531214331599722414574070097459016674840878727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-128531214331599722414574070097459016674840878727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143788943595438190845262779948229805829213435603535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH4)) = N3.frac (143788943595438190845262779948229805829213435603535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143788943595438190845262779948229805829213435603535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143788943595438190845262779948229805829213435603535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH4)) = q11EdgeS002G008082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E2AtanDown ^ 2) 3 2 q11EdgeS002G008082E2AtanH4 q11EdgeS002G008082E2AtanH3 q11EdgeS002G008082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_13ed3ffb9557dfa4 : q11EdgeS002G008082E2AtanH2 = N3.frac (1217430125353936998444480273342231077599654411995824777615331779358586882093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanH2_exact : hsum (-q11EdgeS002G008082E2AtanDown ^ 2) 2 4 = q11EdgeS002G008082E2AtanH2 := by
  have hBridge1 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge8 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (-9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E2AtanH2 = N3.frac (1217430125353936998444480273342231077599654411995824777615331779358586882093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13ed3ffb9557dfa4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E2AtanH3 = N3.frac (143788943595438190845262779948229805829213435603535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dbe554ecc6990731
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9729385810308241200601 : Int) * (143788943595438190845262779948229805829213435603535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1398978107496668391348978934522290773758385707795832072588263627439724535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH3) = N3.frac (-1398978107496668391348978934522290773758385707795832072588263627439724535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1398978107496668391348978934522290773758385707795832072588263627439724535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217430125353936998444480273342231077599654411995824777615331779358586882093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH3)) = N3.frac (1217430125353936998444480273342231077599654411995824777615331779358586882093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217430125353936998444480273342231077599654411995824777615331779358586882093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217430125353936998444480273342231077599654411995824777615331779358586882093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH3)) = q11EdgeS002G008082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E2AtanDown ^ 2) 2 3 q11EdgeS002G008082E2AtanH3 q11EdgeS002G008082E2AtanH2 q11EdgeS002G008082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_42881e027c464a5a : q11EdgeS002G008082E2AtanH1 = N3.frac (2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanH1_exact : hsum (-q11EdgeS002G008082E2AtanDown ^ 2) 1 5 = q11EdgeS002G008082E2AtanH1 := by
  have hBridge1 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge8 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (-9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E2AtanH1 = N3.frac (2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42881e027c464a5a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E2AtanH2 = N3.frac (1217430125353936998444480273342231077599654411995824777615331779358586882093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_13ed3ffb9557dfa4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9729385810308241200601 : Int) * (1217430125353936998444480273342231077599654411995824777615331779358586882093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11844847386660377983786641914743465189035556459291362843753294378584859809702217750565115547737893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH2) = N3.frac (-11844847386660377983786641914743465189035556459291362843753294378584859809702217750565115547737893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11844847386660377983786641914743465189035556459291362843753294378584859809702217750565115547737893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH2)) = N3.frac (2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH2)) = q11EdgeS002G008082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E2AtanDown ^ 2) 1 4 q11EdgeS002G008082E2AtanH2 q11EdgeS002G008082E2AtanH1 q11EdgeS002G008082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c3fccc8a631957aa : q11EdgeS002G008082E2AtanH0 = N3.frac (8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanH0_exact : hsum (-q11EdgeS002G008082E2AtanDown ^ 2) 0 6 = q11EdgeS002G008082E2AtanH0 := by
  have hBridge1 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge8 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (-9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E2AtanH0 = N3.frac (8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3fccc8a631957aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E2AtanH1 = N3.frac (2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42881e027c464a5a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9729385810308241200601 : Int) * (2455220179101990767182463428711089227177088166862642586445079762656078923466937617525956094864007387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23887784371737367528722273248251157713839309085139809894253428561405605502809616752132704980607858596774273556791012839587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH1) = N3.frac (-23887784371737367528722273248251157713839309085139809894253428561405605502809616752132704980607858596774273556791012839587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23887784371737367528722273248251157713839309085139809894253428561405605502809616752132704980607858596774273556791012839587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH1)) = N3.frac (8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082E2AtanDown ^ 2)) * q11EdgeS002G008082E2AtanH1)) = q11EdgeS002G008082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E2AtanDown ^ 2) 0 5 q11EdgeS002G008082E2AtanH1 q11EdgeS002G008082E2AtanH0 q11EdgeS002G008082E2AtanH1_exact hBridge33
theorem q11EdgeS002G008082E2AtanP0_exact : (q11EdgeS002G008082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082E2AtanP0 := by
  have hBridge1 : q11EdgeS002G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80651090d36c929a : q11EdgeS002G008082E2AtanP1 = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanP1_exact : (q11EdgeS002G008082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082E2AtanP1 := by
  have hBridge1 : q11EdgeS002G008082E2AtanP1 = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80651090d36c929a
  have hBridge2 : q11EdgeS002G008082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge10 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9729385810308241200601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E2AtanP0 * (q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9729385810308241200601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9729385810308241200601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E2AtanP0 * (q11EdgeS002G008082E2AtanDown ^ 2)) = q11EdgeS002G008082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2AtanDown ^ 2) 0 q11EdgeS002G008082E2AtanP0 q11EdgeS002G008082E2AtanP1 q11EdgeS002G008082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5b656d6683e47e56 : q11EdgeS002G008082E2AtanP2 = N3.frac (94660948245827351226464478381367945922761201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanP2_exact : (q11EdgeS002G008082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082E2AtanP2 := by
  have hBridge1 : q11EdgeS002G008082E2AtanP2 = N3.frac (94660948245827351226464478381367945922761201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b656d6683e47e56
  have hBridge2 : q11EdgeS002G008082E2AtanP1 = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80651090d36c929a
  have hBridge3 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge10 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9729385810308241200601 : Int) * (9729385810308241200601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (94660948245827351226464478381367945922761201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E2AtanP1 * (q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (94660948245827351226464478381367945922761201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94660948245827351226464478381367945922761201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (94660948245827351226464478381367945922761201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E2AtanP1 * (q11EdgeS002G008082E2AtanDown ^ 2)) = q11EdgeS002G008082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2AtanDown ^ 2) 1 q11EdgeS002G008082E2AtanP1 q11EdgeS002G008082E2AtanP2 q11EdgeS002G008082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c75653daf64f36f3 : q11EdgeS002G008082E2AtanP3 = N3.frac (920992886653275427069972540063342182110512249827926965409260681801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanP3_exact : (q11EdgeS002G008082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082E2AtanP3 := by
  have hBridge1 : q11EdgeS002G008082E2AtanP3 = N3.frac (920992886653275427069972540063342182110512249827926965409260681801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c75653daf64f36f3
  have hBridge2 : q11EdgeS002G008082E2AtanP2 = N3.frac (94660948245827351226464478381367945922761201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5b656d6683e47e56
  have hBridge3 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge10 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94660948245827351226464478381367945922761201 : Int) * (9729385810308241200601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (920992886653275427069972540063342182110512249827926965409260681801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E2AtanP2 * (q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (920992886653275427069972540063342182110512249827926965409260681801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (920992886653275427069972540063342182110512249827926965409260681801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (920992886653275427069972540063342182110512249827926965409260681801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E2AtanP2 * (q11EdgeS002G008082E2AtanDown ^ 2)) = q11EdgeS002G008082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2AtanDown ^ 2) 2 q11EdgeS002G008082E2AtanP2 q11EdgeS002G008082E2AtanP3 q11EdgeS002G008082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c8d9e0791bece614 : q11EdgeS002G008082E2AtanP4 = N3.frac (8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanP4_exact : (q11EdgeS002G008082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082E2AtanP4 := by
  have hBridge1 : q11EdgeS002G008082E2AtanP4 = N3.frac (8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8d9e0791bece614
  have hBridge2 : q11EdgeS002G008082E2AtanP3 = N3.frac (920992886653275427069972540063342182110512249827926965409260681801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c75653daf64f36f3
  have hBridge3 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge10 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (920992886653275427069972540063342182110512249827926965409260681801 : Int) * (9729385810308241200601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E2AtanP3 * (q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E2AtanP3 * (q11EdgeS002G008082E2AtanDown ^ 2)) = q11EdgeS002G008082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2AtanDown ^ 2) 3 q11EdgeS002G008082E2AtanP3 q11EdgeS002G008082E2AtanP4 q11EdgeS002G008082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e499858e2b47c528 : q11EdgeS002G008082E2AtanP5 = N3.frac (87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanP5_exact : (q11EdgeS002G008082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082E2AtanP5 := by
  have hBridge1 : q11EdgeS002G008082E2AtanP5 = N3.frac (87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e499858e2b47c528
  have hBridge2 : q11EdgeS002G008082E2AtanP4 = N3.frac (8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c8d9e0791bece614
  have hBridge3 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge10 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8960695122799204283283267034831117279185679902109439038919299583582267753692124070962401 : Int) * (9729385810308241200601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E2AtanP4 * (q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E2AtanP4 * (q11EdgeS002G008082E2AtanDown ^ 2)) = q11EdgeS002G008082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2AtanDown ^ 2) 4 q11EdgeS002G008082E2AtanP4 q11EdgeS002G008082E2AtanP5 q11EdgeS002G008082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6e7622a98dce4c20 : q11EdgeS002G008082E2AtanP6 = N3.frac (848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanP6_exact : (q11EdgeS002G008082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082E2AtanP6 := by
  have hBridge1 : q11EdgeS002G008082E2AtanP6 = N3.frac (848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e7622a98dce4c20
  have hBridge2 : q11EdgeS002G008082E2AtanP5 = N3.frac (87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e499858e2b47c528
  have hBridge3 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98637649051 : Int) * (-98637649051 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9729385810308241200601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E2AtanDown ^ 2) = (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanDown) := pow_two q11EdgeS002G008082E2AtanDown
  have hBridge10 : (q11EdgeS002G008082E2AtanDown ^ 2) = N3.frac (9729385810308241200601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (87182059978260841055938590355253344147544991270196195732954160745495329319586124605633325007081112205769603001 : Int) * (9729385810308241200601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E2AtanP5 * (q11EdgeS002G008082E2AtanDown ^ 2)) = N3.frac (848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E2AtanP5 * (q11EdgeS002G008082E2AtanDown ^ 2)) = q11EdgeS002G008082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E2AtanDown ^ 2) 5 q11EdgeS002G008082E2AtanP5 q11EdgeS002G008082E2AtanP6 q11EdgeS002G008082E2AtanP5_exact hBridge19
def q11EdgeS002G008082E2AtanSeries : QI := ⟨((-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779 : Rat) / (45045 * 2 ^ 520)), ((-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G008082E2AtanShifted : QI := ⟨((5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G008082E2AtanPositive : QI := ⟨((3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401 : Rat) / (859165191650390625 * 2 ^ 520)), ((17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS002G008082E2AtanValue : QI := ⟨((41115537431 : Rat) / 34359738368), ((657848598897 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_c22b55b0eb505619 : q11EdgeS002G008082E2AtanSeries.lo = N3.frac (-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4477b856b264d377 : q11EdgeS002G008082E2AtanSeries.hi = N3.frac (-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanSeries_exact : atser q11EdgeS002G008082E2AtanRatio = q11EdgeS002G008082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082E2AtanRatio q11EdgeS002G008082E2AtanDown q11EdgeS002G008082E2AtanUp q11EdgeS002G008082E2AtanH0 q11EdgeS002G008082E2AtanP6 q11EdgeS002G008082E2AtanSeries
    q11EdgeS002G008082E2AtanDown_exact q11EdgeS002G008082E2AtanUp_exact q11EdgeS002G008082E2AtanH0_exact q11EdgeS002G008082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E2AtanDown = N3.frac (-98637649051) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082E2AtanUp = N3.frac (-49318824525) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082E2AtanH0 = N3.frac (8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_c3fccc8a631957aa
  have hBridge7 : q11EdgeS002G008082E2AtanP6 = N3.frac (848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6e7622a98dce4c20
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-98637649051 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98637649050 rfl
  have hBridge11 : q11EdgeS002G008082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-98637649051 : Int) * (8923608043199400895629037657742184986838591263068119662063981241851938404785545122639588444135069727328630217328779051708253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-880203718433783352756512096369236695769706018989748004733139700041638653675305378724648479711670127005655691121429966784719241454317903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanH0) = N3.frac (-880203718433783352756512096369236695769706018989748004733139700041638653675305378724648479711670127005655691121429966784719241454317903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS002G008082E2AtanDown) = N3.frac (98637649051) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-98637649051) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (98637649051 : Int) * (848227897265933038286881850840831289196201594308380247675976100299229862191948021322847821859874326361990894420159633598219372603601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (83667205645784785448607598260339245964834820741636689938523388945179011232468462525276928220494049902659095429473300078257910813383399576832651 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS002G008082E2AtanDown) * q11EdgeS002G008082E2AtanP6) = N3.frac (83667205645784785448607598260339245964834820741636689938523388945179011232468462525276928220494049902659095429473300078257910813383399576832651) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (83667205645784785448607598260339245964834820741636689938523388945179011232468462525276928220494049902659095429473300078257910813383399576832651 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (83667205645784785448607598260339245964834820741636689938523388945179011232468462525276928220494049902659095429473300078257910813383399576832651 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS002G008082E2AtanDown) * q11EdgeS002G008082E2AtanP6) / (13 : Rat)) = N3.frac (83667205645784785448607598260339245964834820741636689938523388945179011232468462525276928220494049902659095429473300078257910813383399576832651) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-880203718433783352756512096369236695769706018989748004733139700041638653675305378724648479711670127005655691121429966784719241454317903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (83667205645784785448607598260339245964834820741636689938523388945179011232468462525276928220494049902659095429473300078257910813383399576832651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanH0) - (((-q11EdgeS002G008082E2AtanDown) * q11EdgeS002G008082E2AtanP6) / (13 : Rat))) = N3.frac (-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-880203718433783352756512096369236695769706018989748004733139700041638653675305378724648479711670127005655691121429966784719241454317903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (83667205645784785448607598260339245964834820741636689938523388945179011232468462525276928220494049902659095429473300078257910813383399576832651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13833313022559985779574383672932997355341217283127925785382024104638609888208679148083370352744618068842978331090687036656234566320471690432138132118571053960349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanH0) + (((-q11EdgeS002G008082E2AtanDown) * q11EdgeS002G008082E2AtanP6) / (13 : Rat))) = N3.frac (-13833313022559985779574383672932997355341217283127925785382024104638609888208679148083370352744618068842978331090687036656234566320471690432138132118571053960349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-49318824525 : Int) * 1099511627776 - (-98637649051 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS002G008082E2AtanUp - q11EdgeS002G008082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13833313022559985779574383672932997355341217283127925785382024104638609888208679148083370352744618068842978331090687036656234566320471690432138132118571053960349 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanH0) + (((-q11EdgeS002G008082E2AtanDown) * q11EdgeS002G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G008082E2AtanUp - q11EdgeS002G008082E2AtanDown)) = N3.frac (-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS002G008082E2AtanSeries.lo = N3.frac (-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c22b55b0eb505619
  have hBridge53 : q11EdgeS002G008082E2AtanSeries.hi = N3.frac (-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4477b856b264d377
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanH0) - (((-q11EdgeS002G008082E2AtanDown) * q11EdgeS002G008082E2AtanP6) / (13 : Rat))) = q11EdgeS002G008082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS002G008082E2AtanDown * q11EdgeS002G008082E2AtanH0) + (((-q11EdgeS002G008082E2AtanDown) * q11EdgeS002G008082E2AtanP6) / (13 : Rat))) + (q11EdgeS002G008082E2AtanUp - q11EdgeS002G008082E2AtanDown)) = q11EdgeS002G008082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0ca65c3bae769f7f : q11EdgeS002G008082E2AtanShifted.lo = N3.frac (5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_98413950e0c1ad3b : q11EdgeS002G008082E2AtanShifted.hi = N3.frac (1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanShifted_exact : atanS q11EdgeS002G008082E2AtanReduced = q11EdgeS002G008082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082E2AtanReduced q11EdgeS002G008082E2AtanRatio q11EdgeS002G008082E2AtanIndex q11EdgeS002G008082E2AtanSeries q11EdgeS002G008082E2AtanShifted
    q11EdgeS002G008082E2AtanIndex_exact q11EdgeS002G008082E2AtanRatio_exact q11EdgeS002G008082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS002G008082E2AtanSeries.lo = N3.frac (-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c22b55b0eb505619
  have hBridge9 : q11EdgeS002G008082E2AtanSeries.hi = N3.frac (-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4477b856b264d377
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13833313022560565593309508961496156205997161434102462090689763646899883855294069238631211359189918237955546354856512464187560816290014017754074879077638504231779 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS002G008082E2AtanSeries.lo) = N3.frac (5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13833313022419366616125399802870413308125184106885480182045680479148159162962354278108234010386298880430483335249792632543870804992146236367664591306949212982429 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS002G008082E2AtanSeries.hi) = N3.frac (1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS002G008082E2AtanShifted.lo = N3.frac (5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ca65c3bae769f7f
  have hBridge21 : q11EdgeS002G008082E2AtanShifted.hi = N3.frac (1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98413950e0c1ad3b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS002G008082E2AtanSeries.lo) = q11EdgeS002G008082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS002G008082E2AtanSeries.hi) = q11EdgeS002G008082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS002G008082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_80ec514f6f17b971 : q11EdgeS002G008082E2AtanPositive.lo = N3.frac (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_085d8f8396f3c07d : q11EdgeS002G008082E2AtanPositive.hi = N3.frac (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E2AtanPositive_exact : atanP q11EdgeS002G008082E2AtanMagnitude = q11EdgeS002G008082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082E2AtanMagnitude q11EdgeS002G008082E2AtanReduced q11EdgeS002G008082E2AtanShifted q11EdgeS002G008082E2AtanPositive
    q11EdgeS002G008082E2AtanReduced_exact q11EdgeS002G008082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E2AtanMagnitude = N3.frac (1982312093260214676601) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (1 : Int) * 778406414850000000000 < (1982312093260214676601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1203905678410214676600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082E2AtanShifted.lo = N3.frac (5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ca65c3bae769f7f
  have hBridge24 : q11EdgeS002G008082E2AtanShifted.hi = N3.frac (1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_98413950e0c1ad3b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1103446178759087044968665443444375377947100105831646116482760272963088699023978335419447059847994153086536607138352640682226571742850359011035010121503884867311211766214939031 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082E2AtanShifted.hi) = N3.frac (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5517230893781969441024250529988330198300863727632705242583399560435102700707774504495298601742441443193856916353392170519080573761021661139125916568078038174788223352083507213 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082E2AtanShifted.lo) = N3.frac (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082E2AtanPositive.lo = N3.frac (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80ec514f6f17b971
  have hBridge46 : q11EdgeS002G008082E2AtanPositive.hi = N3.frac (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_085d8f8396f3c07d
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082E2AtanShifted.hi) = q11EdgeS002G008082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082E2AtanShifted.lo) = q11EdgeS002G008082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082E2AtanValue_exact : atanI q11EdgeS002G008082E2AtanArgument = q11EdgeS002G008082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082E2AtanArgument q11EdgeS002G008082E2AtanMagnitude q11EdgeS002G008082E2AtanPositive q11EdgeS002G008082E2AtanValue
    q11EdgeS002G008082E2AtanMagnitude_exact q11EdgeS002G008082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E2AtanArgument = N3.frac (1982312093260214676601) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (0 : Int) * 778406414850000000000 ≤ (1982312093260214676601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1982312093260214676601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082E2AtanPositive.lo = N3.frac (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80ec514f6f17b971
  have hBridge10 : q11EdgeS002G008082E2AtanPositive.hi = N3.frac (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_085d8f8396f3c07d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1315697197792 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 297997624272080170172418561220260937503734398674633992904101477949730871568255782679203844856243961816012646426377459725929674477080946317147253360555405754081172486331826176 rfl
  have hInt13 : (3528828416933012341025928282128704313438786456954739195094796192371434731812961995102274129691983317210798758061217978199819271349096060070385744274219103961385772180214263401 : Int) * 1099511627776 < ((1315697197792 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2650999974381554040522464036651723138728238420605563075941395715568076065612715523815134181320163093361221167304141408246274151945107204284596417144713432645918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS002G008082E2AtanPositive.lo) = N3.frac (1315697197792) 1099511627776 := root129_rdn_cert (1315697197792 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1315697197794 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1550786095346388808997553215218373490529435440547043004212989195052951005254679465081368373909402716571366138993412648789665299774079214866322890540141908605000089241839992831 rfl
  have hInt17 : (17644142084678527489022443037843409113895941151246020917210182086719519380198064577951252519386970190955178360298871100270579487041973405967282951071091609733740288142694225907 : Int) * 1099511627776 ≤ (1315697197794 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13194201897921782244476859774141546890630428655853942340014496772536083680650177067390321756972632559314802929659181691071353832336861538142395461986202283394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS002G008082E2AtanPositive.hi) = N3.frac (1315697197794) 1099511627776 := root129_rup_cert (1315697197794 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082E2AtanValue.lo = N3.frac (41115537431) (34359738368) := rfl
  have hBridge20 : q11EdgeS002G008082E2AtanValue.hi = N3.frac (657848598897) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1315697197792 : Int) * 34359738368 = (41115537431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082E2AtanPositive.lo) = q11EdgeS002G008082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1315697197794 : Int) * 549755813888 = (657848598897 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082E2AtanPositive.hi) = q11EdgeS002G008082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082E2 : EV := ⟨⟨((-37647082887 : Rat) / 68719476736), ((-602353326137 : Rat) / 1099511627776)⟩, ⟨((-1886946121457 : Rat) / 2199023255552), ((-943473060593 : Rat) / 1099511627776)⟩, ⟨((41115537431 : Rat) / 34359738368), ((657848598897 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G008082E2AtU_exact : edge q11EdgeS002G008082E2U q11EdgeS002G008082Y = q11EdgeS002G008082E2 := by
  refine q11Edge082_exact q11EdgeS002G008082E2U q11EdgeS002G008082Y q11EdgeS002G008082E2LogArgument q11EdgeS002G008082E2AtanArgument q11EdgeS002G008082E2LogValue q11EdgeS002G008082E2AtanValue q11EdgeS002G008082E2
    q11EdgeS002G008082E2LogArgument_exact q11EdgeS002G008082E2AtanArgument_exact q11EdgeS002G008082E2LogValue_exact q11EdgeS002G008082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E2U = N3.frac (1982312093260214676601) (5023108504669233245000) := rfl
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
  have hInt17 : 0 < (5023108504669233245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5023108504669233244999 rfl
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (1982312093260214676601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1982312093260214676601 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082E2LogValue.lo = N3.frac (-1886946121457) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G008082E2LogValue.hi = N3.frac (-943473060593) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1886946121457 : Int) * (2199023255552 : Int) = (-1886946121457 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.lo) = N3.frac (-1886946121457) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-943473060593 : Int) * (1099511627776 : Int) = (-943473060593 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.hi) = N3.frac (-943473060593) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082E2AtanValue.lo = N3.frac (41115537431) (34359738368) := rfl
  have hBridge37 : q11EdgeS002G008082E2AtanValue.hi = N3.frac (657848598897) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1886946121457 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4085969377009 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4085969377009) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1982312093260214676601 : Int) * (-4085969377009 : Int) * (11045932416928675883351529226240000 : Int) = (-8099666508735846069876986379666409 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.lo) - (1 : Rat))) = N3.frac (-8099666508735846069876986379666409) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269676084397672751058386944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (41115537431 : Int) * (269676084397672751058386944 : Int) = (50007184509837014453671875 : Int) * 1004621700933846649 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082E2AtanValue.lo) = N3.frac (50007184509837014453671875) (269676084397672751058386944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269676084397672751058386944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-8099666508735846069876986379666409 : Int) * 269676084397672751058386944 + (50007184509837014453671875 : Int) * 11045932416928675883351529226240000) * (11045932416928675883351529226240000 : Int) = (-6051372231212921957854586379666409 : Int) * 11045932416928675883351529226240000 * 269676084397672751058386944 := rfl
  have hBridge57 : ((q11EdgeS002G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E2AtanValue.lo)) = N3.frac (-6051372231212921957854586379666409) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-943473060593 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-2042984688369 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2042984688369) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1982312093260214676601 : Int) * (-2042984688369 : Int) * (5522966208464337941675764613120000 : Int) = (-4049833254099319746301734101153769 : Int) * 5023108504669233245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS002G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.hi) - (1 : Rat))) = N3.frac (-4049833254099319746301734101153769) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (657848598897 : Int) * (4314817350362764016934191104 : Int) = (800114952158608491281953125 : Int) * 1004621700933846649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082E2AtanValue.hi) = N3.frac (800114952158608491281953125) (4314817350362764016934191104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4314817350362764016934191104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5522966208464337941675764613120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4049833254099319746301734101153769 : Int) * 4314817350362764016934191104 + (800114952158608491281953125 : Int) * 5522966208464337941675764613120000) * (5522966208464337941675764613120000 : Int) = (-3025686115336300877460834101153769 : Int) * 5522966208464337941675764613120000 * 4314817350362764016934191104 := rfl
  have hBridge77 : ((q11EdgeS002G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E2AtanValue.hi)) = N3.frac (-3025686115336300877460834101153769) (5522966208464337941675764613120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11045932416928675883351529226240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-602353326192 : Int) * 11045932416928675883351529226240000 ≤ (-6051372231212921957854586379666409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9620790437138287201151978219503616 rfl
  have hInt80 : (-6051372231212921957854586379666409 : Int) * 1099511627776 < ((-602353326192 : Int)+1) * 11045932416928675883351529226240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1425141979790388682199551006736383 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E2AtanValue.lo))) = N3.frac (-602353326192) 1099511627776 := root129_rdn_cert (-602353326192 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5522966208464337941675764613120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-602353326137 : Int)-1) * 5522966208464337941675764613120000 < (-3025686115336300877460834101153769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3614392885010652010920360863072255 rfl
  have hInt84 : (-3025686115336300877460834101153769 : Int) * 1099511627776 ≤ (-602353326137 : Int) * 5522966208464337941675764613120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1908573323453685930755403750047744 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E2AtanValue.hi))) = N3.frac (-602353326137) 1099511627776 := root129_rup_cert (-602353326137 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082E2.g.lo = N3.frac (-37647082887) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-602353326192 : Int) * 68719476736 = (-37647082887 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E2AtanValue.lo))) = q11EdgeS002G008082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082E2.g.hi = N3.frac (-602353326137) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-602353326137 : Int) * 1099511627776 = (-602353326137 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E2AtanValue.hi))) = q11EdgeS002G008082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082E2.l.lo = N3.frac (-1886946121457) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1886946121457 : Int) * 2199023255552 = (-1886946121457 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.lo) = q11EdgeS002G008082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082E2.l.hi = N3.frac (-943473060593) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-943473060593 : Int) * 1099511627776 = (-943473060593 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E2LogValue.hi) = q11EdgeS002G008082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082E2.a.lo = N3.frac (41115537431) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (41115537431 : Int) * 34359738368 = (41115537431 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS002G008082E2AtanValue.lo = q11EdgeS002G008082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082E2.a.hi = N3.frac (657848598897) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (657848598897 : Int) * 549755813888 = (657848598897 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G008082E2AtanValue.hi = q11EdgeS002G008082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082E2_exact : edge (q11EdgeS002G008082X - 2) q11EdgeS002G008082Y = q11EdgeS002G008082E2 := by
  rw [q11EdgeS002G008082E2U_exact]
  exact q11EdgeS002G008082E2AtU_exact

end Li2Lean.P0.Q11Data
end
