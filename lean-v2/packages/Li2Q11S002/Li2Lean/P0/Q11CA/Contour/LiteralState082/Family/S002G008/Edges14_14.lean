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
def q11EdgeS002G008082E0U : Rat := ((12028529102598681166601 : Rat) / 5023108504669233245000)
def q11EdgeS002G008082E0LogArgument : Rat := ((145291428918743064375439796983846734317893201 : Rat) / 25231619049680380424685904096213230025000000)
def q11EdgeS002G008082E0AtanArgument : Rat := ((12028529102598681166601 : Rat) / 778406414850000000000)
theorem q11EdgeS002G008082E0U_exact : q11EdgeS002G008082X = q11EdgeS002G008082E0U := by
  have hBridge1 : q11EdgeS002G008082X = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082E0U = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12028529102598681166601 : Int) * 5023108504669233245000 = (12028529102598681166601 : Int) * 5023108504669233245000 := rfl
  have hBridge6 : q11EdgeS002G008082X = q11EdgeS002G008082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS002G008082E0LogArgument_exact : q11EdgeS002G008082E0U ^ 2 + q11EdgeS002G008082Y ^ 2 = q11EdgeS002G008082E0LogArgument := by
  have hBridge1 : q11EdgeS002G008082E0U = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hInt2 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12028529102598681166601 : Int) * (12028529102598681166601 : Int) * (25231619049680380424685904096213230025000000 : Int) = (144685512372063434074917296983846734317893201 : Int) * 5023108504669233245000 * 5023108504669233245000 := rfl
  have hBridge6 : (q11EdgeS002G008082E0U * q11EdgeS002G008082E0U) = N3.frac (144685512372063434074917296983846734317893201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0U ^ 2) = (q11EdgeS002G008082E0U * q11EdgeS002G008082E0U) := pow_two q11EdgeS002G008082E0U
  have hBridge8 : (q11EdgeS002G008082E0U ^ 2) = N3.frac (144685512372063434074917296983846734317893201) (25231619049680380424685904096213230025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((144685512372063434074917296983846734317893201 : Int) * 1009264761987215216987436163848529201 + (24236661867185212020900000000000000 : Int) * 25231619049680380424685904096213230025000000) * (25231619049680380424685904096213230025000000 : Int) = (145291428918743064375439796983846734317893201 : Int) * 25231619049680380424685904096213230025000000 * 1009264761987215216987436163848529201 := rfl
  have hBridge21 : ((q11EdgeS002G008082E0U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = N3.frac (145291428918743064375439796983846734317893201) (25231619049680380424685904096213230025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G008082E0LogArgument = N3.frac (145291428918743064375439796983846734317893201) (25231619049680380424685904096213230025000000) := rfl
  have hInt23 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145291428918743064375439796983846734317893201 : Int) * 25231619049680380424685904096213230025000000 = (145291428918743064375439796983846734317893201 : Int) * 25231619049680380424685904096213230025000000 := rfl
  have hBridge26 : ((q11EdgeS002G008082E0U ^ 2) + (q11EdgeS002G008082Y ^ 2)) = q11EdgeS002G008082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G008082E0AtanArgument_exact : q11EdgeS002G008082E0U / q11EdgeS002G008082Y = q11EdgeS002G008082E0AtanArgument := by
  have hBridge1 : q11EdgeS002G008082E0U = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
  have hBridge2 : q11EdgeS002G008082Y = N3.frac (155681282970000000) (1004621700933846649) := rfl
  have hInt3 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (155681282970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12028529102598681166601 : Int) * 1004621700933846649 * (778406414850000000000 : Int) = (12028529102598681166601 : Int) * 5023108504669233245000 * (155681282970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G008082E0U / q11EdgeS002G008082Y) = N3.frac (12028529102598681166601) (778406414850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G008082E0AtanArgument = N3.frac (12028529102598681166601) (778406414850000000000) := rfl
  have hInt10 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12028529102598681166601 : Int) * 778406414850000000000 = (12028529102598681166601 : Int) * 778406414850000000000 := rfl
  have hBridge13 : (q11EdgeS002G008082E0U / q11EdgeS002G008082Y) = q11EdgeS002G008082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G008082E0LogK : Int := 3
def q11EdgeS002G008082E0LogDown : Rat := ((791415798555 : Rat) / 1099511627776)
def q11EdgeS002G008082E0LogUp : Rat := ((197853949639 : Rat) / 274877906944)
def q11EdgeS002G008082E0LogY : Rat := ((-308095829221 : Rat) / 1890927426331)
theorem q11EdgeS002G008082E0LogK_exact : logRed q11EdgeS002G008082E0LogArgument = q11EdgeS002G008082E0LogK := by
  have hBridge1 : q11EdgeS002G008082E0LogArgument = N3.frac (145291428918743064375439796983846734317893201) (25231619049680380424685904096213230025000000) := rfl
  have hInt2 : (25231619049680380424685904096213230025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (11261350629821928344162102269181731195346801 : Int) * 145291428918743064375439796983846734317893201 + (-64846323231982265354389197639005864402897395 : Int) * 25231619049680380424685904096213230025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G008082E0LogArgument.num = (145291428918743064375439796983846734317893201 : Int) ∧ q11EdgeS002G008082E0LogArgument.den = (25231619049680380424685904096213230025000000 : Nat) := N3.canonical hInt2 (11261350629821928344162102269181731195346801) (-64846323231982265354389197639005864402897395) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145291428918743064375439796983846734317893201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145291428918743064375439796983846734317893201 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145291428918743064375439796983846734317893201 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25231619049680380424685904096213230025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25231619049680380424685904096213230025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25231619049680380424685904096213230025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100926476198721521698743616384852920100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145291428918743064375439796983846734317893201 : Int) * 1 * (100926476198721521698743616384852920100000000 : Int) = (145291428918743064375439796983846734317893201 : Int) * 25231619049680380424685904096213230025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G008082E0LogArgument / pow2z (2 : Int)) = N3.frac (145291428918743064375439796983846734317893201) (100926476198721521698743616384852920100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100926476198721521698743616384852920100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100926476198721521698743616384852920099999999 rfl
  have hInt41 : (4 : Int) * 100926476198721521698743616384852920100000000 < (145291428918743064375439796983846734317893201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32168381961343106331344925412128522553679602 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G008082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G008082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G008082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145291428918743064375439796983846734317893201 : Int) - (Nat.log2 25231619049680380424685904096213230025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G008082E0LogArgument (2) he hBridge42
theorem q11EdgeS002G008082E0LogDown_exact : rdn (q11EdgeS002G008082E0LogArgument / pow2z q11EdgeS002G008082E0LogK) = q11EdgeS002G008082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G008082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogArgument = N3.frac (145291428918743064375439796983846734317893201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201852952397443043397487232769705840200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145291428918743064375439796983846734317893201 : Int) * 1 * (201852952397443043397487232769705840200000000 : Int) = (145291428918743064375439796983846734317893201 : Int) * 25231619049680380424685904096213230025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E0LogArgument / pow2z q11EdgeS002G008082E0LogK) = N3.frac (145291428918743064375439796983846734317893201) (201852952397443043397487232769705840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201852952397443043397487232769705840200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (791415798555 : Int) * 201852952397443043397487232769705840200000000 ≤ (145291428918743064375439796983846734317893201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41398416798289374746386093638333563433150976 rfl
  have hInt18 : (145291428918743064375439796983846734317893201 : Int) * 1099511627776 < ((791415798555 : Int)+1) * 201852952397443043397487232769705840200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160454535599153668651101139131372276766849023 rfl
  have hBridge19 : (rdn (q11EdgeS002G008082E0LogArgument / pow2z q11EdgeS002G008082E0LogK)) = N3.frac (791415798555) 1099511627776 := root129_rdn_cert (791415798555 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082E0LogDown = N3.frac (791415798555) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791415798555 : Int) * 1099511627776 = (791415798555 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G008082E0LogArgument / pow2z q11EdgeS002G008082E0LogK)) = q11EdgeS002G008082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082E0LogUp_exact : rup (q11EdgeS002G008082E0LogArgument / pow2z q11EdgeS002G008082E0LogK) = q11EdgeS002G008082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G008082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS002G008082E0LogK]
  have hBridge8 : pow2z q11EdgeS002G008082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogArgument = N3.frac (145291428918743064375439796983846734317893201) (25231619049680380424685904096213230025000000) := rfl
  have hInt10 : (25231619049680380424685904096213230025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201852952397443043397487232769705840200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145291428918743064375439796983846734317893201 : Int) * 1 * (201852952397443043397487232769705840200000000 : Int) = (145291428918743064375439796983846734317893201 : Int) * 25231619049680380424685904096213230025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E0LogArgument / pow2z q11EdgeS002G008082E0LogK) = N3.frac (145291428918743064375439796983846734317893201) (201852952397443043397487232769705840200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201852952397443043397487232769705840200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((791415798556 : Int)-1) * 201852952397443043397487232769705840200000000 < (145291428918743064375439796983846734317893201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41398416798289374746386093638333563433150975 rfl
  have hInt18 : (145291428918743064375439796983846734317893201 : Int) * 1099511627776 ≤ (791415798556 : Int) * 201852952397443043397487232769705840200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160454535599153668651101139131372276766849024 rfl
  have hBridge19 : (rup (q11EdgeS002G008082E0LogArgument / pow2z q11EdgeS002G008082E0LogK)) = N3.frac (791415798556) 1099511627776 := root129_rup_cert (791415798556 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G008082E0LogUp = N3.frac (197853949639) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (791415798556 : Int) * 274877906944 = (197853949639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G008082E0LogArgument / pow2z q11EdgeS002G008082E0LogK)) = q11EdgeS002G008082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G008082E0LogY_exact : logCoordinate q11EdgeS002G008082E0LogDown = q11EdgeS002G008082E0LogY := by
  have hBridge1 : q11EdgeS002G008082E0LogDown = N3.frac (791415798555) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((791415798555 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-308095829221 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G008082E0LogDown - (1 : Rat)) = N3.frac (-308095829221) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((791415798555 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1890927426331 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G008082E0LogDown + (1 : Rat)) = N3.frac (1890927426331) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-308095829221 : Int) * 1099511627776 * (1890927426331 : Int) = (-308095829221 : Int) * 1099511627776 * (1890927426331 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G008082E0LogDown - (1 : Rat)) / (q11EdgeS002G008082E0LogDown + (1 : Rat))) = N3.frac (-308095829221) (1890927426331) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G008082E0LogDown = ((q11EdgeS002G008082E0LogDown - (1 : Rat)) / (q11EdgeS002G008082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G008082E0LogDown = N3.frac (-308095829221) (1890927426331) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt23 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-308095829221 : Int) * 1890927426331 = (-308095829221 : Int) * 1890927426331 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G008082E0LogDown = q11EdgeS002G008082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G008082E0LogH0 : Rat := ((2043336636206612173022942607439640081759455631929991241188071796592680300225296086507451498196726918636340270785280010327979788 : Rat) / 2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465)
def q11EdgeS002G008082E0LogH1 : Rat := ((191856188058248170255951329751482266124474725346228946657819212013506698338498309664497823230696796803 : Rat) / 566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065)
def q11EdgeS002G008082E0LogH2 : Rat := ((32293196743344544147390781739390216861444951149343960216751811118410064312928 : Rat) / 158398988799330834536943047414863545076813667830875184382122552097410110331665)
def q11EdgeS002G008082E0LogH3 : Rat := ((1292413272027118458003561528704509921427744938037759 : Rat) / 8859978713944315421466269142161454690809466386167653)
def q11EdgeS002G008082E0LogH4 : Rat := ((40185979208008954130538740 : Rat) / 353985046633427163780034539)
def q11EdgeS002G008082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082E0LogP1 : Rat := ((94923039983375597466841 : Rat) / 3575606531650779432121561)
def q11EdgeS002G008082E0LogP2 : Rat := ((9010383519685522347014064592864503376094519281 : Rat) / 12784962069183716336892163264302243421081481076721)
def q11EdgeS002G008082E0LogP3 : Rat := ((855292995104657382557115829862302250091737597569536005980727232661321 : Rat) / 45713993881480760328122091606021225130393554929545507758188326723639281481)
def q11EdgeS002G008082E0LogP4 : Rat := ((81187011171820461876353393825751204034584175659012181019977895035525618555052119206480756961 : Rat) / 163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841)
def q11EdgeS002G008082E0LogP5 : Rat := ((7706517907593475021323148136842735824064690022848804188577704599216841732511177810117892328405791507007963777430201 : Rat) / 584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801)
def q11EdgeS002G008082E0LogP6 : Rat := ((731526107475095477363225881093384350911072545016489083776795222837399074576297763171438687532149523926597972902368465608742852024289465041 : Rat) / 2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361)
theorem q11EdgeS002G008082E0LogH6_exact : hsum (q11EdgeS002G008082E0LogY ^ 2) 6 0 = q11EdgeS002G008082E0LogH6 := by
  have hBridge1 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt2 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge6 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge8 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G008082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G008082E0LogH5_exact : hsum (q11EdgeS002G008082E0LogY ^ 2) 5 1 = q11EdgeS002G008082E0LogH5 := by
  have hBridge1 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt2 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge6 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge8 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94923039983375597466841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3575606531650779432121561 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH6)) = q11EdgeS002G008082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 5 0 q11EdgeS002G008082E0LogH6 q11EdgeS002G008082E0LogH5 q11EdgeS002G008082E0LogH6_exact hBridge32
theorem q11EdgeS002G008082E0LogH4_exact : hsum (q11EdgeS002G008082E0LogY ^ 2) 4 2 = q11EdgeS002G008082E0LogH4 := by
  have hBridge1 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt2 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge6 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge8 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogH4 = N3.frac (40185979208008954130538740) (353985046633427163780034539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39331671848158573753337171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94923039983375597466841 : Int) * (1 : Int) * (39331671848158573753337171 : Int) = (94923039983375597466841 : Int) * 3575606531650779432121561 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH5) = N3.frac (94923039983375597466841) (39331671848158573753337171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39331671848158573753337171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (353985046633427163780034539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39331671848158573753337171 + (94923039983375597466841 : Int) * 9) * (353985046633427163780034539 : Int) = (40185979208008954130538740 : Int) * 9 * 39331671848158573753337171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH5)) = N3.frac (40185979208008954130538740) (353985046633427163780034539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (353985046633427163780034539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (353985046633427163780034539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40185979208008954130538740 : Int) * 353985046633427163780034539 = (40185979208008954130538740 : Int) * 353985046633427163780034539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH5)) = q11EdgeS002G008082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 4 1 q11EdgeS002G008082E0LogH5 q11EdgeS002G008082E0LogH4 q11EdgeS002G008082E0LogH5_exact hBridge32
theorem q11EdgeS002G008082E0LogH3_exact : hsum (q11EdgeS002G008082E0LogY ^ 2) 3 3 = q11EdgeS002G008082E0LogH3 := by
  have hBridge1 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt2 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge6 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge8 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogH3 = N3.frac (1292413272027118458003561528704509921427744938037759) (8859978713944315421466269142161454690809466386167653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E0LogH4 = N3.frac (40185979208008954130538740) (353985046633427163780034539) := rfl
  have hInt19 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (353985046633427163780034539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1265711244849187917352324163165922098687066626595379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94923039983375597466841 : Int) * (40185979208008954130538740 : Int) * (1265711244849187917352324163165922098687066626595379 : Int) = (3814575311132934378748195076941117534382615920340 : Int) * 3575606531650779432121561 * 353985046633427163780034539 := rfl
  have hBridge23 : ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH4) = N3.frac (3814575311132934378748195076941117534382615920340) (1265711244849187917352324163165922098687066626595379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1265711244849187917352324163165922098687066626595379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8859978713944315421466269142161454690809466386167653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1265711244849187917352324163165922098687066626595379 + (3814575311132934378748195076941117534382615920340 : Int) * 7) * (8859978713944315421466269142161454690809466386167653 : Int) = (1292413272027118458003561528704509921427744938037759 : Int) * 7 * 1265711244849187917352324163165922098687066626595379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH4)) = N3.frac (1292413272027118458003561528704509921427744938037759) (8859978713944315421466269142161454690809466386167653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8859978713944315421466269142161454690809466386167653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8859978713944315421466269142161454690809466386167653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1292413272027118458003561528704509921427744938037759 : Int) * 8859978713944315421466269142161454690809466386167653 = (1292413272027118458003561528704509921427744938037759 : Int) * 8859978713944315421466269142161454690809466386167653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH4)) = q11EdgeS002G008082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 3 2 q11EdgeS002G008082E0LogH4 q11EdgeS002G008082E0LogH3 q11EdgeS002G008082E0LogH4_exact hBridge32
theorem q11EdgeS002G008082E0LogH2_exact : hsum (q11EdgeS002G008082E0LogY ^ 2) 2 4 = q11EdgeS002G008082E0LogH2 := by
  have hBridge1 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt2 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge6 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge8 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogH2 = N3.frac (32293196743344544147390781739390216861444951149343960216751811118410064312928) (158398988799330834536943047414863545076813667830875184382122552097410110331665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E0LogH3 = N3.frac (1292413272027118458003561528704509921427744938037759) (8859978713944315421466269142161454690809466386167653) := rfl
  have hInt19 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8859978713944315421466269142161454690809466386167653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31679797759866166907388609482972709015362733566175036876424510419482022066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94923039983375597466841 : Int) * (1292413272027118458003561528704509921427744938037759 : Int) * (31679797759866166907388609482972709015362733566175036876424510419482022066333 : Int) = (122679796695675448000434451283501569216443516633784668065460139785608449319 : Int) * 3575606531650779432121561 * 8859978713944315421466269142161454690809466386167653 := rfl
  have hBridge23 : ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH3) = N3.frac (122679796695675448000434451283501569216443516633784668065460139785608449319) (31679797759866166907388609482972709015362733566175036876424510419482022066333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31679797759866166907388609482972709015362733566175036876424510419482022066333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (158398988799330834536943047414863545076813667830875184382122552097410110331665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31679797759866166907388609482972709015362733566175036876424510419482022066333 + (122679796695675448000434451283501569216443516633784668065460139785608449319 : Int) * 5) * (158398988799330834536943047414863545076813667830875184382122552097410110331665 : Int) = (32293196743344544147390781739390216861444951149343960216751811118410064312928 : Int) * 5 * 31679797759866166907388609482972709015362733566175036876424510419482022066333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH3)) = N3.frac (32293196743344544147390781739390216861444951149343960216751811118410064312928) (158398988799330834536943047414863545076813667830875184382122552097410110331665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (158398988799330834536943047414863545076813667830875184382122552097410110331665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (158398988799330834536943047414863545076813667830875184382122552097410110331665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (32293196743344544147390781739390216861444951149343960216751811118410064312928 : Int) * 158398988799330834536943047414863545076813667830875184382122552097410110331665 = (32293196743344544147390781739390216861444951149343960216751811118410064312928 : Int) * 158398988799330834536943047414863545076813667830875184382122552097410110331665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH3)) = q11EdgeS002G008082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 2 3 q11EdgeS002G008082E0LogH3 q11EdgeS002G008082E0LogH2 q11EdgeS002G008082E0LogH3_exact hBridge32
theorem q11EdgeS002G008082E0LogH1_exact : hsum (q11EdgeS002G008082E0LogY ^ 2) 1 5 = q11EdgeS002G008082E0LogH1 := by
  have hBridge1 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt2 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge6 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge8 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogH1 = N3.frac (191856188058248170255951329751482266124474725346228946657819212013506698338498309664497823230696796803) (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E0LogH2 = N3.frac (32293196743344544147390781739390216861444951149343960216751811118410064312928) (158398988799330834536943047414863545076813667830875184382122552097410110331665) := rfl
  have hInt19 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (158398988799330834536943047414863545076813667830875184382122552097410110331665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94923039983375597466841 : Int) * (32293196743344544147390781739390216861444951149343960216751811118410064312928 : Int) * (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 : Int) = (3065368405659508796140682061781601710939009554383834909004956096116917543714939687055639651927620448 : Int) * 3575606531650779432121561 * 158398988799330834536943047414863545076813667830875184382122552097410110331665 := rfl
  have hBridge23 : ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH2) = N3.frac (3065368405659508796140682061781601710939009554383834909004956096116917543714939687055639651927620448) (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 + (3065368405659508796140682061781601710939009554383834909004956096116917543714939687055639651927620448 : Int) * 3) * (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 : Int) = (191856188058248170255951329751482266124474725346228946657819212013506698338498309664497823230696796803 : Int) * 3 * 566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH2)) = N3.frac (191856188058248170255951329751482266124474725346228946657819212013506698338498309664497823230696796803) (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (191856188058248170255951329751482266124474725346228946657819212013506698338498309664497823230696796803 : Int) * 566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 = (191856188058248170255951329751482266124474725346228946657819212013506698338498309664497823230696796803 : Int) * 566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH2)) = q11EdgeS002G008082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 1 4 q11EdgeS002G008082E0LogH2 q11EdgeS002G008082E0LogH1 q11EdgeS002G008082E0LogH2_exact hBridge32
theorem q11EdgeS002G008082E0LogH0_exact : hsum (q11EdgeS002G008082E0LogY ^ 2) 0 6 = q11EdgeS002G008082E0LogH0 := by
  have hBridge1 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt2 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge6 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge8 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G008082E0LogH0 = N3.frac (2043336636206612173022942607439640081759455631929991241188071796592680300225296086507451498196726918636340270785280010327979788) (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G008082E0LogH1 = N3.frac (191856188058248170255951329751482266124474725346228946657819212013506698338498309664497823230696796803) (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065) := rfl
  have hInt19 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94923039983375597466841 : Int) * (191856188058248170255951329751482266124474725346228946657819212013506698338498309664497823230696796803 : Int) * (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 : Int) = (18211572610111118896374707945006227202908203026134320755103920090580354871681210547434367698801844046877003893979539707309323 : Int) * 3575606531650779432121561 * 566372458957765984379431943069101993240607147375535335246442767752169342384350109932326550736307529065 := rfl
  have hBridge23 : ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH1) = N3.frac (18211572610111118896374707945006227202908203026134320755103920090580354871681210547434367698801844046877003893979539707309323) (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 + (18211572610111118896374707945006227202908203026134320755103920090580354871681210547434367698801844046877003893979539707309323 : Int) * 1) * (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 : Int) = (2043336636206612173022942607439640081759455631929991241188071796592680300225296086507451498196726918636340270785280010327979788 : Int) * 1 * 2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH1)) = N3.frac (2043336636206612173022942607439640081759455631929991241188071796592680300225296086507451498196726918636340270785280010327979788) (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2043336636206612173022942607439640081759455631929991241188071796592680300225296086507451498196726918636340270785280010327979788 : Int) * 2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 = (2043336636206612173022942607439640081759455631929991241188071796592680300225296086507451498196726918636340270785280010327979788 : Int) * 2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G008082E0LogY ^ 2) * q11EdgeS002G008082E0LogH1)) = q11EdgeS002G008082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 0 5 q11EdgeS002G008082E0LogH1 q11EdgeS002G008082E0LogH0 q11EdgeS002G008082E0LogH1_exact hBridge32
theorem q11EdgeS002G008082E0LogP0_exact : (q11EdgeS002G008082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G008082E0LogP0 := by
  have hBridge1 : q11EdgeS002G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G008082E0LogP1_exact : (q11EdgeS002G008082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G008082E0LogP1 := by
  have hBridge1 : q11EdgeS002G008082E0LogP1 = N3.frac (94923039983375597466841) (3575606531650779432121561) := rfl
  have hBridge2 : q11EdgeS002G008082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt4 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge8 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge10 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94923039983375597466841 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1 * 3575606531650779432121561 := rfl
  have hBridge15 : (q11EdgeS002G008082E0LogP0 * (q11EdgeS002G008082E0LogY ^ 2)) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94923039983375597466841 : Int) * 3575606531650779432121561 = (94923039983375597466841 : Int) * 3575606531650779432121561 := rfl
  have hBridge19 : (q11EdgeS002G008082E0LogP0 * (q11EdgeS002G008082E0LogY ^ 2)) = q11EdgeS002G008082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 0 q11EdgeS002G008082E0LogP0 q11EdgeS002G008082E0LogP1 q11EdgeS002G008082E0LogP0_exact hBridge19
theorem q11EdgeS002G008082E0LogP2_exact : (q11EdgeS002G008082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G008082E0LogP2 := by
  have hBridge1 : q11EdgeS002G008082E0LogP2 = N3.frac (9010383519685522347014064592864503376094519281) (12784962069183716336892163264302243421081481076721) := rfl
  have hBridge2 : q11EdgeS002G008082E0LogP1 = N3.frac (94923039983375597466841) (3575606531650779432121561) := rfl
  have hBridge3 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt4 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge8 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge10 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge9.trans hBridge8
  have hInt11 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12784962069183716336892163264302243421081481076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94923039983375597466841 : Int) * (94923039983375597466841 : Int) * (12784962069183716336892163264302243421081481076721 : Int) = (9010383519685522347014064592864503376094519281 : Int) * 3575606531650779432121561 * 3575606531650779432121561 := rfl
  have hBridge15 : (q11EdgeS002G008082E0LogP1 * (q11EdgeS002G008082E0LogY ^ 2)) = N3.frac (9010383519685522347014064592864503376094519281) (12784962069183716336892163264302243421081481076721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12784962069183716336892163264302243421081481076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12784962069183716336892163264302243421081481076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9010383519685522347014064592864503376094519281 : Int) * 12784962069183716336892163264302243421081481076721 = (9010383519685522347014064592864503376094519281 : Int) * 12784962069183716336892163264302243421081481076721 := rfl
  have hBridge19 : (q11EdgeS002G008082E0LogP1 * (q11EdgeS002G008082E0LogY ^ 2)) = q11EdgeS002G008082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 1 q11EdgeS002G008082E0LogP1 q11EdgeS002G008082E0LogP2 q11EdgeS002G008082E0LogP1_exact hBridge19
theorem q11EdgeS002G008082E0LogP3_exact : (q11EdgeS002G008082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G008082E0LogP3 := by
  have hBridge1 : q11EdgeS002G008082E0LogP3 = N3.frac (855292995104657382557115829862302250091737597569536005980727232661321) (45713993881480760328122091606021225130393554929545507758188326723639281481) := rfl
  have hBridge2 : q11EdgeS002G008082E0LogP2 = N3.frac (9010383519685522347014064592864503376094519281) (12784962069183716336892163264302243421081481076721) := rfl
  have hBridge3 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt4 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge8 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge10 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge9.trans hBridge8
  have hInt11 : (12784962069183716336892163264302243421081481076721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45713993881480760328122091606021225130393554929545507758188326723639281481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9010383519685522347014064592864503376094519281 : Int) * (94923039983375597466841 : Int) * (45713993881480760328122091606021225130393554929545507758188326723639281481 : Int) = (855292995104657382557115829862302250091737597569536005980727232661321 : Int) * 12784962069183716336892163264302243421081481076721 * 3575606531650779432121561 := rfl
  have hBridge15 : (q11EdgeS002G008082E0LogP2 * (q11EdgeS002G008082E0LogY ^ 2)) = N3.frac (855292995104657382557115829862302250091737597569536005980727232661321) (45713993881480760328122091606021225130393554929545507758188326723639281481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45713993881480760328122091606021225130393554929545507758188326723639281481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45713993881480760328122091606021225130393554929545507758188326723639281481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (855292995104657382557115829862302250091737597569536005980727232661321 : Int) * 45713993881480760328122091606021225130393554929545507758188326723639281481 = (855292995104657382557115829862302250091737597569536005980727232661321 : Int) * 45713993881480760328122091606021225130393554929545507758188326723639281481 := rfl
  have hBridge19 : (q11EdgeS002G008082E0LogP2 * (q11EdgeS002G008082E0LogY ^ 2)) = q11EdgeS002G008082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 2 q11EdgeS002G008082E0LogP2 q11EdgeS002G008082E0LogP3 q11EdgeS002G008082E0LogP2_exact hBridge19
theorem q11EdgeS002G008082E0LogP4_exact : (q11EdgeS002G008082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G008082E0LogP4 := by
  have hBridge1 : q11EdgeS002G008082E0LogP4 = N3.frac (81187011171820461876353393825751204034584175659012181019977895035525618555052119206480756961) (163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841) := rfl
  have hBridge2 : q11EdgeS002G008082E0LogP3 = N3.frac (855292995104657382557115829862302250091737597569536005980727232661321) (45713993881480760328122091606021225130393554929545507758188326723639281481) := rfl
  have hBridge3 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt4 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge8 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge10 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge9.trans hBridge8
  have hInt11 : (45713993881480760328122091606021225130393554929545507758188326723639281481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (855292995104657382557115829862302250091737597569536005980727232661321 : Int) * (94923039983375597466841 : Int) * (163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841 : Int) = (81187011171820461876353393825751204034584175659012181019977895035525618555052119206480756961 : Int) * 45713993881480760328122091606021225130393554929545507758188326723639281481 * 3575606531650779432121561 := rfl
  have hBridge15 : (q11EdgeS002G008082E0LogP3 * (q11EdgeS002G008082E0LogY ^ 2)) = N3.frac (81187011171820461876353393825751204034584175659012181019977895035525618555052119206480756961) (163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (81187011171820461876353393825751204034584175659012181019977895035525618555052119206480756961 : Int) * 163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841 = (81187011171820461876353393825751204034584175659012181019977895035525618555052119206480756961 : Int) * 163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841 := rfl
  have hBridge19 : (q11EdgeS002G008082E0LogP3 * (q11EdgeS002G008082E0LogY ^ 2)) = q11EdgeS002G008082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 3 q11EdgeS002G008082E0LogP3 q11EdgeS002G008082E0LogP4 q11EdgeS002G008082E0LogP3_exact hBridge19
theorem q11EdgeS002G008082E0LogP5_exact : (q11EdgeS002G008082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G008082E0LogP5 := by
  have hBridge1 : q11EdgeS002G008082E0LogP5 = N3.frac (7706517907593475021323148136842735824064690022848804188577704599216841732511177810117892328405791507007963777430201) (584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801) := rfl
  have hBridge2 : q11EdgeS002G008082E0LogP4 = N3.frac (81187011171820461876353393825751204034584175659012181019977895035525618555052119206480756961) (163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841) := rfl
  have hBridge3 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt4 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge8 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge10 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge9.trans hBridge8
  have hInt11 : (163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (81187011171820461876353393825751204034584175659012181019977895035525618555052119206480756961 : Int) * (94923039983375597466841 : Int) * (584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801 : Int) = (7706517907593475021323148136842735824064690022848804188577704599216841732511177810117892328405791507007963777430201 : Int) * 163455255110466373558277617047359882609121831854411352163475546248822321034444476170945613488111841 * 3575606531650779432121561 := rfl
  have hBridge15 : (q11EdgeS002G008082E0LogP4 * (q11EdgeS002G008082E0LogY ^ 2)) = N3.frac (7706517907593475021323148136842735824064690022848804188577704599216841732511177810117892328405791507007963777430201) (584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7706517907593475021323148136842735824064690022848804188577704599216841732511177810117892328405791507007963777430201 : Int) * 584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801 = (7706517907593475021323148136842735824064690022848804188577704599216841732511177810117892328405791507007963777430201 : Int) * 584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801 := rfl
  have hBridge19 : (q11EdgeS002G008082E0LogP4 * (q11EdgeS002G008082E0LogY ^ 2)) = q11EdgeS002G008082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 4 q11EdgeS002G008082E0LogP4 q11EdgeS002G008082E0LogP5 q11EdgeS002G008082E0LogP4_exact hBridge19
theorem q11EdgeS002G008082E0LogP6_exact : (q11EdgeS002G008082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G008082E0LogP6 := by
  have hBridge1 : q11EdgeS002G008082E0LogP6 = N3.frac (731526107475095477363225881093384350911072545016489083776795222837399074576297763171438687532149523926597972902368465608742852024289465041) (2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361) := rfl
  have hBridge2 : q11EdgeS002G008082E0LogP5 = N3.frac (7706517907593475021323148136842735824064690022848804188577704599216841732511177810117892328405791507007963777430201) (584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801) := rfl
  have hBridge3 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hInt4 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge8 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge10 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge9.trans hBridge8
  have hInt11 : (584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7706517907593475021323148136842735824064690022848804188577704599216841732511177810117892328405791507007963777430201 : Int) * (94923039983375597466841 : Int) * (2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361 : Int) = (731526107475095477363225881093384350911072545016489083776795222837399074576297763171438687532149523926597972902368465608742852024289465041 : Int) * 584451677805628009848937344731496061921081509063162170399124928283434327663380916582977526839228015754534853359682675503801 * 3575606531650779432121561 := rfl
  have hBridge15 : (q11EdgeS002G008082E0LogP5 * (q11EdgeS002G008082E0LogY ^ 2)) = N3.frac (731526107475095477363225881093384350911072545016489083776795222837399074576297763171438687532149523926597972902368465608742852024289465041) (2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (731526107475095477363225881093384350911072545016489083776795222837399074576297763171438687532149523926597972902368465608742852024289465041 : Int) * 2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361 = (731526107475095477363225881093384350911072545016489083776795222837399074576297763171438687532149523926597972902368465608742852024289465041 : Int) * 2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361 := rfl
  have hBridge19 : (q11EdgeS002G008082E0LogP5 * (q11EdgeS002G008082E0LogY ^ 2)) = q11EdgeS002G008082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0LogY ^ 2) 5 q11EdgeS002G008082E0LogP5 q11EdgeS002G008082E0LogP6 q11EdgeS002G008082E0LogP5_exact hBridge19
def q11EdgeS002G008082E0LogPositive : QI := ⟨((1924853046701 : Rat) / 1099511627776), ((1924853046961 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082E0LogPositive_exact : logPos q11EdgeS002G008082E0LogArgument q11EdgeS002G008082E0LogK = q11EdgeS002G008082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G008082E0LogArgument q11EdgeS002G008082E0LogK q11EdgeS002G008082E0LogDown q11EdgeS002G008082E0LogUp q11EdgeS002G008082E0LogY q11EdgeS002G008082E0LogH0 q11EdgeS002G008082E0LogP6 q11EdgeS002G008082E0LogPositive
    q11EdgeS002G008082E0LogDown_exact q11EdgeS002G008082E0LogUp_exact q11EdgeS002G008082E0LogY_exact q11EdgeS002G008082E0LogH0_exact q11EdgeS002G008082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E0LogDown = N3.frac (791415798555) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082E0LogUp = N3.frac (197853949639) (274877906944) := rfl
  have hBridge6 : q11EdgeS002G008082E0LogY = N3.frac (-308095829221) (1890927426331) := rfl
  have hBridge7 : q11EdgeS002G008082E0LogH0 = N3.frac (2043336636206612173022942607439640081759455631929991241188071796592680300225296086507451498196726918636340270785280010327979788) (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465) := rfl
  have hBridge8 : q11EdgeS002G008082E0LogP6 = N3.frac (731526107475095477363225881093384350911072545016489083776795222837399074576297763171438687532149523926597972902368465608742852024289465041) (2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (791415798555 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791415798554 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G008082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1890927426331 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1890927426330 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-308095829221 : Int) * 1 < (0 : Int) * 1890927426331 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 308095829220 rfl
  have hBridge16 : q11EdgeS002G008082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G008082E0LogY) = N3.frac (308095829221) (1890927426331) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-308095829221) (1890927426331))
  have hInt18 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-308095829221 : Int) * (2043336636206612173022942607439640081759455631929991241188071796592680300225296086507451498196726918636340270785280010327979788 : Int) * (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 : Int) = (-629543495309724989330656228896607794695467719577029216073105989385305079476863830892759419132359366185355454272306525622674376961587785148 : Int) * 1890927426331 * 2025125063596501054126567899494633854556547428903856920432967876502099945353614875960017130497925074589463266891300470620670465 := rfl
  have hBridge22 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0) = N3.frac (-629543495309724989330656228896607794695467719577029216073105989385305079476863830892759419132359366185355454272306525622674376961587785148) (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-629543495309724989330656228896607794695467719577029216073105989385305079476863830892759419132359366185355454272306525622674376961587785148 : Int) * (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 : Int) = (-1259086990619449978661312457793215589390935439154058432146211978770610158953727661785518838264718732370710908544613051245348753923175570296 : Int) * 1 * 3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) = N3.frac (-1259086990619449978661312457793215589390935439154058432146211978770610158953727661785518838264718732370710908544613051245348753923175570296) (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3951601964182287095261166389505167009100627465471209149392834080196920723230526622498232968835642153983455878660391678077888071855359333456517168100626680948491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (308095829221 : Int) * (731526107475095477363225881093384350911072545016489083776795222837399074576297763171438687532149523926597972902368465608742852024289465041 : Int) * (3951601964182287095261166389505167009100627465471209149392834080196920723230526622498232968835642153983455878660391678077888071855359333456517168100626680948491 : Int) = (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061 : Int) * 1890927426331 * 2089769236596060391557232826290247557918997322639721994068262088954611191824000927048000128791169223516026609091335306735699165498191314337949553361 := rfl
  have hBridge32 : ((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) = N3.frac (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061) (3951601964182287095261166389505167009100627465471209149392834080196920723230526622498232968835642153983455878660391678077888071855359333456517168100626680948491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1890927426331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-308095829221 : Int) * (-308095829221 : Int) * (3575606531650779432121561 : Int) = (94923039983375597466841 : Int) * 1890927426331 * 1890927426331 := rfl
  have hBridge37 : (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) = N3.frac (94923039983375597466841) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G008082E0LogY ^ 2) = (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogY) := pow_two q11EdgeS002G008082E0LogY
  have hBridge39 : (q11EdgeS002G008082E0LogY ^ 2) = N3.frac (94923039983375597466841) (3575606531650779432121561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3575606531650779432121561 - (94923039983375597466841 : Int) * 1) * (3575606531650779432121561 : Int) = (3480683491667403834654720 : Int) * 1 * 3575606531650779432121561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2)) = N3.frac (3480683491667403834654720) (3575606531650779432121561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3951601964182287095261166389505167009100627465471209149392834080196920723230526622498232968835642153983455878660391678077888071855359333456517168100626680948491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3575606531650779432121561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3846697224825720868867772190068977259889829064309512120314850547244236359396545706280016425925492150983679084701623535306489957750940052159475002928691224248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3480683491667403834654720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061 : Int) * 3575606531650779432121561 * (3846697224825720868867772190068977259889829064309512120314850547244236359396545706280016425925492150983679084701623535306489957750940052159475002928691224248320 : Int) = (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061 : Int) * 3951601964182287095261166389505167009100627465471209149392834080196920723230526622498232968835642153983455878660391678077888071855359333456517168100626680948491 * (3480683491667403834654720 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))) = N3.frac (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061) (3846697224825720868867772190068977259889829064309512120314850547244236359396545706280016425925492150983679084701623535306489957750940052159475002928691224248320) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3846697224825720868867772190068977259889829064309512120314850547244236359396545706280016425925492150983679084701623535306489957750940052159475002928691224248320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061 : Int) * (1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160 : Int) = (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061 : Int) * 1 * 3846697224825720868867772190068977259889829064309512120314850547244236359396545706280016425925492150983679084701623535306489957750940052159475002928691224248320 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2)))) = N3.frac (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061) (1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS002G008082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS002G008082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G008082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G008082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((197853949639 : Int) * 1099511627776 - (791415798555 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G008082E0LogUp - q11EdgeS002G008082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (791415798555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (791415798555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (791415798555 : Int) = (1 : Int) * 1099511627776 * (791415798555 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G008082E0LogUp - q11EdgeS002G008082E0LogDown) / q11EdgeS002G008082E0LogDown) = N3.frac (1) (791415798555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (88858705893474152070845537590593374703455051385549729979273047641341859902060205815068379438878868687722986856607503665579918024046715204883872567652767280136192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1259086990619449978661312457793215589390935439154058432146211978770610158953727661785518838264718732370710908544613051245348753923175570296 : Int) * 1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160 - (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061 : Int) * 3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915) * (88858705893474152070845537590593374703455051385549729979273047641341859902060205815068379438878868687722986856607503665579918024046715204883872567652767280136192 : Int) = (-29216555362561301857986131985686051325912173642014118094499131610026023442600433685711678220602853478057487061249885257352819701199458887300913116331321517241399 : Int) * 3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 * 1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) = N3.frac (-29216555362561301857986131985686051325912173642014118094499131610026023442600433685711678220602853478057487061249885257352819701199458887300913116331321517241399) (88858705893474152070845537590593374703455051385549729979273047641341859902060205815068379438878868687722986856607503665579918024046715204883872567652767280136192) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G008082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (88858705893474152070845537590593374703455051385549729979273047641341859902060205815068379438878868687722986856607503665579918024046715204883872567652767280136192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-29216555362561301857986131985686051325912173642014118094499131610026023442600433685711678220602853478057487061249885257352819701199458887300913116331321517241399 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 88858705893474152070845537590593374703455051385549729979273047641341859902060205815068379438878868687722986856607503665579918024046715204883872567652767280136192) * (42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 : Int) = (74176754480476241861416749177469860474668968836212932711260040762631323029223985299535355428565624388287709580442267996967253008193648472992526031730574981865499793287344285021 : Int) * 88858705893474152070845537590593374703455051385549729979273047641341859902060205815068379438878868687722986856607503665579918024046715204883872567652767280136192 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) + ((q11EdgeS002G008082E0LogK : Rat) * L2.lo)) = N3.frac (74176754480476241861416749177469860474668968836212932711260040762631323029223985299535355428565624388287709580442267996967253008193648472992526031730574981865499793287344285021) (42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1259086990619449978661312457793215589390935439154058432146211978770610158953727661785518838264718732370710908544613051245348753923175570296 : Int) * 1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160 + (225380142679349907704369912446994597731211742587342055384306262657999944332482478576511877218777521670725582398852900486607049541779961165141385763061 : Int) * 3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915) * (444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960 : Int) = (-146082776708680883372071002569011357079049364058250765397143628462580623865006194146951486000665780115212220294374207218494058481184837548202223523361287363672813 : Int) * 3829364524504934436936279565321508670141794407042305366993775392918114100384446719106430995431113229829124981673430162044353480552115013915 * 1923348612412860434433886095034488629944914532154756060157425273622118179698272853140008212962746075491839542350811767653244978875470026079737501464345612124160 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) = N3.frac (-146082776708680883372071002569011357079049364058250765397143628462580623865006194146951486000665780115212220294374207218494058481184837548202223523361287363672813) (444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (791415798555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-146082776708680883372071002569011357079049364058250765397143628462580623865006194146951486000665780115212220294374207218494058481184837548202223523361287363672813 : Int) * 791415798555 + (1 : Int) * 444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960) * (444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960 : Int) = (-146082776708119492595846190741904694843948556362425205208181412743679425592215910197992845883396732837348715850880181884236258565728991875227371904941387291605741 : Int) * 444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960 * 791415798555 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) + ((q11EdgeS002G008082E0LogUp - q11EdgeS002G008082E0LogDown) / q11EdgeS002G008082E0LogDown)) = N3.frac (-146082776708119492595846190741904694843948556362425205208181412743679425592215910197992845883396732837348715850880181884236258565728991875227371904941387291605741) (444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G008082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-146082776708119492595846190741904694843948556362425205208181412743679425592215910197992845883396732837348715850880181884236258565728991875227371904941387291605741 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960) * (42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 : Int) = (74176754490459973769777931368834880660776127011824837416771712885322853025187592510189201512983772204007766605107378340217879070884136822550487729030143255664872665498303863459 : Int) * 444293529467370760354227687952966873517275256927748649896365238206709299510301029075341897194394343438614934283037518327899590120233576024419362838263836400680960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) + ((q11EdgeS002G008082E0LogUp - q11EdgeS002G008082E0LogDown) / q11EdgeS002G008082E0LogDown)) + ((q11EdgeS002G008082E0LogK : Rat) * L2.hi)) = N3.frac (74176754490459973769777931368834880660776127011824837416771712885322853025187592510189201512983772204007766605107378340217879070884136822550487729030143255664872665498303863459) (42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1924853046701 : Int) * 42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 ≤ (74176754480476241861416749177469860474668968836212932711260040762631323029223985299535355428565624388287709580442267996967253008193648472992526031730574981865499793287344285021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2320828937535983765353888548082912090852553210239193218849518412646248479064959317761685112122334629620322492033516123035820143769758349958328363596970717159432923570604343296 rfl
  have hInt115 : (74176754480476241861416749177469860474668968836212932711260040762631323029223985299535355428565624388287709580442267996967253008193648472992526031730574981865499793287344285021 : Int) * 1099511627776 < ((1924853046701 : Int)+1) * 42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40050303862315506289179849392988300059461325509829609604824229432689645105215152860596573821364064395210966254136291151582289570760573836208374177588774178840567076429395656703 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) + ((q11EdgeS002G008082E0LogK : Rat) * L2.lo))) = N3.frac (1924853046701) 1099511627776 := root129_rdn_cert (1924853046701 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1924853046961 : Int)-1) * 42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 < (74176754490459973769777931368834880660776127011824837416771712885322853025187592510189201512983772204007766605107378340217879070884136822550487729030143255664872665498303863459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5426755617394355400571838024418911592109772313351796475514158660526283993217142676534236036483767919395392016203389316854071375251877991290466423683961425808035078874735837183 rfl
  have hInt119 : (74176754490459973769777931368834880660776127011824837416771712885322853025187592510189201512983772204007766605107378340217879070884136822550487729030143255664872665498303863459 : Int) * 1099511627776 ≤ (1924853046961 : Int) * 42371132799851490054533737941071212150313878720068802823673747845335893584280112178358258933486399024831288746169807274618109714530332186166702541185744896000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36944377182457134653961899916652300558204106406717006348159589184809609591062969501824022897002631105435896729966417957764038339278454194876236117501783470191964921125264162816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) + ((q11EdgeS002G008082E0LogUp - q11EdgeS002G008082E0LogDown) / q11EdgeS002G008082E0LogDown)) + ((q11EdgeS002G008082E0LogK : Rat) * L2.hi))) = N3.frac (1924853046961) 1099511627776 := root129_rup_cert (1924853046961 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G008082E0LogPositive.lo = N3.frac (1924853046701) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G008082E0LogPositive.hi = N3.frac (1924853046961) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1924853046701 : Int) * 1099511627776 = (1924853046701 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) + ((q11EdgeS002G008082E0LogK : Rat) * L2.lo))) = q11EdgeS002G008082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1924853046961 : Int) * 1099511627776 = (1924853046961 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G008082E0LogY * q11EdgeS002G008082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS002G008082E0LogY) * q11EdgeS002G008082E0LogP6) / ((1 : Rat) - (q11EdgeS002G008082E0LogY ^ 2))))) + ((q11EdgeS002G008082E0LogUp - q11EdgeS002G008082E0LogDown) / q11EdgeS002G008082E0LogDown)) + ((q11EdgeS002G008082E0LogK : Rat) * L2.hi))) = q11EdgeS002G008082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G008082E0LogValue : QI := ⟨((1924853046701 : Rat) / 1099511627776), ((1924853046961 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G008082E0LogValue_exact : logI q11EdgeS002G008082E0LogArgument = q11EdgeS002G008082E0LogValue := by
  refine q11LogI082_exact q11EdgeS002G008082E0LogArgument q11EdgeS002G008082E0LogK q11EdgeS002G008082E0LogPositive q11EdgeS002G008082E0LogValue q11EdgeS002G008082E0LogK_exact q11EdgeS002G008082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E0LogArgument = N3.frac (145291428918743064375439796983846734317893201) (25231619049680380424685904096213230025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25231619049680380424685904096213230025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25231619049680380424685904096213230024999999 rfl
  have hInt7 : (0 : Int) * 25231619049680380424685904096213230025000000 < (145291428918743064375439796983846734317893201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145291428918743064375439796983846734317893200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G008082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082E0LogPositive.lo = N3.frac (1924853046701) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G008082E0LogPositive.hi = N3.frac (1924853046961) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G008082E0LogValue.lo = N3.frac (1924853046701) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G008082E0LogValue.hi = N3.frac (1924853046961) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1924853046701 : Int) * 1099511627776 = (1924853046701 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G008082E0LogPositive.lo = q11EdgeS002G008082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1924853046961 : Int) * 1099511627776 = (1924853046961 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G008082E0LogPositive.hi = q11EdgeS002G008082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G008082E0AtanMagnitude : Rat := ((12028529102598681166601 : Rat) / 778406414850000000000)
def q11EdgeS002G008082E0AtanReduced : Rat := ((778406414850000000000 : Rat) / 12028529102598681166601)
def q11EdgeS002G008082E0AtanRatio : Rat := ((778406414850000000000 : Rat) / 12028529102598681166601)
def q11EdgeS002G008082E0AtanDown : Rat := ((71153080893 : Rat) / 1099511627776)
def q11EdgeS002G008082E0AtanUp : Rat := ((35576540447 : Rat) / 549755813888)
def q11EdgeS002G008082E0AtanIndex : Nat := 0
theorem q11EdgeS002G008082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G008082E0AtanArgument = q11EdgeS002G008082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS002G008082E0AtanArgument = N3.frac (12028529102598681166601) (778406414850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (0 : Int) * 778406414850000000000 ≤ (12028529102598681166601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12028529102598681166601 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G008082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G008082E0AtanMagnitude = N3.frac (12028529102598681166601) (778406414850000000000) := rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12028529102598681166601 : Int) * 778406414850000000000 = (12028529102598681166601 : Int) * 778406414850000000000 := rfl
  have hBridge11 : q11EdgeS002G008082E0AtanArgument = q11EdgeS002G008082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G008082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS002G008082E0AtanMagnitude = q11EdgeS002G008082E0AtanReduced := by
  have hBridge1 : q11EdgeS002G008082E0AtanMagnitude = N3.frac (12028529102598681166601) (778406414850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt5 : (1 : Int) * 778406414850000000000 < (12028529102598681166601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11250122687748681166600 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (778406414850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 778406414850000000000 * (12028529102598681166601 : Int) = (778406414850000000000 : Int) * 1 * (12028529102598681166601 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G008082E0AtanMagnitude) = N3.frac (778406414850000000000) (12028529102598681166601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G008082E0AtanReduced = N3.frac (778406414850000000000) (12028529102598681166601) := rfl
  have hInt14 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (778406414850000000000 : Int) * 12028529102598681166601 = (778406414850000000000 : Int) * 12028529102598681166601 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G008082E0AtanMagnitude) = q11EdgeS002G008082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G008082E0AtanIndex_exact : atIdx q11EdgeS002G008082E0AtanReduced = q11EdgeS002G008082E0AtanIndex := by
  have hBridge1 : q11EdgeS002G008082E0AtanReduced = N3.frac (778406414850000000000) (12028529102598681166601) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12028529102598681166601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12028529102598681166600 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (778406414850000000000 : Int) * 8 < (1 : Int) * 12028529102598681166601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5801277783798681166600 rfl
  have hBridge13 : q11EdgeS002G008082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G008082E0AtanIndex]
theorem q11EdgeS002G008082E0AtanRatio_exact : (q11EdgeS002G008082E0AtanReduced - (q11EdgeS002G008082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS002G008082E0AtanReduced * ((q11EdgeS002G008082E0AtanIndex : Rat) / 4)) = q11EdgeS002G008082E0AtanRatio := by
  have hBridge1 : q11EdgeS002G008082E0AtanReduced = N3.frac (778406414850000000000) (12028529102598681166601) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G008082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G008082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G008082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G008082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((778406414850000000000 : Int) * 1 - (0 : Int) * 12028529102598681166601) * (12028529102598681166601 : Int) = (778406414850000000000 : Int) * 12028529102598681166601 * 1 := rfl
  have hBridge16 : (q11EdgeS002G008082E0AtanReduced - ((q11EdgeS002G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (778406414850000000000) (12028529102598681166601) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (778406414850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12028529102598681166601 * 1 := rfl
  have hBridge22 : (q11EdgeS002G008082E0AtanReduced * ((q11EdgeS002G008082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G008082E0AtanReduced * ((q11EdgeS002G008082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (778406414850000000000 : Int) * 1 * (12028529102598681166601 : Int) = (778406414850000000000 : Int) * 12028529102598681166601 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082E0AtanReduced - ((q11EdgeS002G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082E0AtanReduced * ((q11EdgeS002G008082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (778406414850000000000) (12028529102598681166601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G008082E0AtanRatio = N3.frac (778406414850000000000) (12028529102598681166601) := rfl
  have hInt35 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12028529102598681166601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (778406414850000000000 : Int) * 12028529102598681166601 = (778406414850000000000 : Int) * 12028529102598681166601 := rfl
  have hBridge38 : ((q11EdgeS002G008082E0AtanReduced - ((q11EdgeS002G008082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G008082E0AtanReduced * ((q11EdgeS002G008082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G008082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G008082E0AtanDown_exact : rdn q11EdgeS002G008082E0AtanRatio = q11EdgeS002G008082E0AtanDown := by
  have hBridge1 : q11EdgeS002G008082E0AtanRatio = N3.frac (778406414850000000000) (12028529102598681166601) := rfl
  have hInt2 : 0 < (12028529102598681166601 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71153080893 : Int) * 12028529102598681166601 ≤ (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1995181311323437145307 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 < ((71153080893 : Int)+1) * 12028529102598681166601 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10033347791275244021293 rfl
  have hBridge5 : (rdn q11EdgeS002G008082E0AtanRatio) = N3.frac (71153080893) 1099511627776 := root129_rdn_cert (71153080893 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71153080893 : Int) * 1099511627776 = (71153080893 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G008082E0AtanRatio) = q11EdgeS002G008082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G008082E0AtanUp_exact : rup q11EdgeS002G008082E0AtanRatio = q11EdgeS002G008082E0AtanUp := by
  have hBridge1 : q11EdgeS002G008082E0AtanRatio = N3.frac (778406414850000000000) (12028529102598681166601) := rfl
  have hInt2 : 0 < (12028529102598681166601 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71153080894 : Int)-1) * 12028529102598681166601 < (778406414850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1995181311323437145306 rfl
  have hInt4 : (778406414850000000000 : Int) * 1099511627776 ≤ (71153080894 : Int) * 12028529102598681166601 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10033347791275244021294 rfl
  have hBridge5 : (rup q11EdgeS002G008082E0AtanRatio) = N3.frac (71153080894) 1099511627776 := root129_rup_cert (71153080894 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G008082E0AtanUp = N3.frac (35576540447) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71153080894 : Int) * 549755813888 = (35576540447 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G008082E0AtanRatio) = q11EdgeS002G008082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G008082E0AtanH0 : Rat := ((992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS002G008082E0AtanH1 : Rat := ((820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS002G008082E0AtanH2 : Rat := ((135641587150111001228392007148627836395518308934950881699418145547541798357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS002G008082E0AtanH3 : Rat := ((16024333133205080388747856825460253853551735414071 : Rat) / (77 * 2 ^ 160))
def q11EdgeS002G008082E0AtanH4 : Rat := ((13252619167475828706670895 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G008082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G008082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G008082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G008082E0AtanP1 : Rat := ((5062760920565801677449 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G008082E0AtanP2 : Rat := ((25631548138808283642438616524364102235147601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G008082E0AtanP3 : Rat := ((129766400250759686729766002019125161601489983997238362891908149849 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G008082E0AtanP4 : Rat := ((656976259992046389225300080755355309846379442166250007777340397192757326932998256055201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G008082E0AtanP5 : Rat := ((3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G008082E0AtanP6 : Rat := ((16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G008082E0AtanH6_exact : hsum (-q11EdgeS002G008082E0AtanDown ^ 2) 6 0 = q11EdgeS002G008082E0AtanH6 := by
  have hBridge1 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge8 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (-5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G008082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G008082E0AtanH5_exact : hsum (-q11EdgeS002G008082E0AtanDown ^ 2) 5 1 = q11EdgeS002G008082E0AtanH5 := by
  have hBridge1 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge8 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (-5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5062760920565801677449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH6)) = q11EdgeS002G008082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E0AtanDown ^ 2) 5 0 q11EdgeS002G008082E0AtanH6 q11EdgeS002G008082E0AtanH5 q11EdgeS002G008082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e3cb05bcfca51a24 : q11EdgeS002G008082E0AtanH4 = N3.frac (13252619167475828706670895) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanH4_exact : hsum (-q11EdgeS002G008082E0AtanDown ^ 2) 4 2 = q11EdgeS002G008082E0AtanH4 := by
  have hBridge1 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge8 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (-5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E0AtanH4 = N3.frac (13252619167475828706670895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3cb05bcfca51a24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5062760920565801677449 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5062760920565801677449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH5) = N3.frac (-5062760920565801677449) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5062760920565801677449 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252619167475828706670895 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH5)) = N3.frac (13252619167475828706670895) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252619167475828706670895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252619167475828706670895 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH5)) = q11EdgeS002G008082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E0AtanDown ^ 2) 4 1 q11EdgeS002G008082E0AtanH5 q11EdgeS002G008082E0AtanH4 q11EdgeS002G008082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_556f9fd5c2ef71aa : q11EdgeS002G008082E0AtanH3 = N3.frac (16024333133205080388747856825460253853551735414071) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanH3_exact : hsum (-q11EdgeS002G008082E0AtanDown ^ 2) 3 3 = q11EdgeS002G008082E0AtanH3 := by
  have hBridge1 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge8 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (-5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E0AtanH3 = N3.frac (16024333133205080388747856825460253853551735414071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_556f9fd5c2ef71aa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E0AtanH4 = N3.frac (13252619167475828706670895) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e3cb05bcfca51a24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5062760920565801677449 : Int) * (13252619167475828706670895 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7454982490693101641810904916979908951931794095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH4) = N3.frac (-7454982490693101641810904916979908951931794095) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7454982490693101641810904916979908951931794095 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16024333133205080388747856825460253853551735414071 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH4)) = N3.frac (16024333133205080388747856825460253853551735414071) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16024333133205080388747856825460253853551735414071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16024333133205080388747856825460253853551735414071 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH4)) = q11EdgeS002G008082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E0AtanDown ^ 2) 3 2 q11EdgeS002G008082E0AtanH4 q11EdgeS002G008082E0AtanH3 q11EdgeS002G008082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8975a43b053869ba : q11EdgeS002G008082E0AtanH2 = N3.frac (135641587150111001228392007148627836395518308934950881699418145547541798357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanH2_exact : hsum (-q11EdgeS002G008082E0AtanDown ^ 2) 2 4 = q11EdgeS002G008082E0AtanH2 := by
  have hBridge1 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge8 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (-5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E0AtanH2 = N3.frac (135641587150111001228392007148627836395518308934950881699418145547541798357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8975a43b053869ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E0AtanH3 = N3.frac (16024333133205080388747856825460253853551735414071) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_556f9fd5c2ef71aa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5062760920565801677449 : Int) * (16024333133205080388747856825460253853551735414071 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-81127367564918429904380081715377864639590224894355615189106390397984879 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH3) = N3.frac (-81127367564918429904380081715377864639590224894355615189106390397984879) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-81127367564918429904380081715377864639590224894355615189106390397984879 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135641587150111001228392007148627836395518308934950881699418145547541798357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH3)) = N3.frac (135641587150111001228392007148627836395518308934950881699418145547541798357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135641587150111001228392007148627836395518308934950881699418145547541798357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135641587150111001228392007148627836395518308934950881699418145547541798357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH3)) = q11EdgeS002G008082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E0AtanDown ^ 2) 2 3 q11EdgeS002G008082E0AtanH3 q11EdgeS002G008082E0AtanH2 q11EdgeS002G008082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3a0defb0939bd4c1 : q11EdgeS002G008082E0AtanH1 = N3.frac (820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanH1_exact : hsum (-q11EdgeS002G008082E0AtanDown ^ 2) 1 5 = q11EdgeS002G008082E0AtanH1 := by
  have hBridge1 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge8 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (-5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E0AtanH1 = N3.frac (820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a0defb0939bd4c1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E0AtanH2 = N3.frac (135641587150111001228392007148627836395518308934950881699418145547541798357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8975a43b053869ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5062760920565801677449 : Int) * (135641587150111001228392007148627836395518308934950881699418145547541798357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-686720926627102388222552576094006738937021386911555939008544387506918961346407788528832712151293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH2) = N3.frac (-686720926627102388222552576094006738937021386911555939008544387506918961346407788528832712151293) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-686720926627102388222552576094006738937021386911555939008544387506918961346407788528832712151293 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH2)) = N3.frac (820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH2)) = q11EdgeS002G008082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E0AtanDown ^ 2) 1 4 q11EdgeS002G008082E0AtanH2 q11EdgeS002G008082E0AtanH1 q11EdgeS002G008082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_577a250a5aa8da68 : q11EdgeS002G008082E0AtanH0 = N3.frac (992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanH0_exact : hsum (-q11EdgeS002G008082E0AtanDown ^ 2) 0 6 = q11EdgeS002G008082E0AtanH0 := by
  have hBridge1 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge8 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (-5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G008082E0AtanH0 = N3.frac (992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_577a250a5aa8da68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G008082E0AtanH1 = N3.frac (820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3a0defb0939bd4c1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5062760920565801677449 : Int) * (820294846049669074557415699146995543905230176946576648612585385849033837541507388393253905334127881 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1384318896640601723166507490463937208312440240206640182260399222760887660769632912068524698026644130240876774632426618523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH1) = N3.frac (-1384318896640601723166507490463937208312440240206640182260399222760887660769632912068524698026644130240876774632426618523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1384318896640601723166507490463937208312440240206640182260399222760887660769632912068524698026644130240876774632426618523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH1)) = N3.frac (992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G008082E0AtanDown ^ 2)) * q11EdgeS002G008082E0AtanH1)) = q11EdgeS002G008082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G008082E0AtanDown ^ 2) 0 5 q11EdgeS002G008082E0AtanH1 q11EdgeS002G008082E0AtanH0 q11EdgeS002G008082E0AtanH1_exact hBridge33
theorem q11EdgeS002G008082E0AtanP0_exact : (q11EdgeS002G008082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G008082E0AtanP0 := by
  have hBridge1 : q11EdgeS002G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G008082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e69ffb6568606623 : q11EdgeS002G008082E0AtanP1 = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanP1_exact : (q11EdgeS002G008082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G008082E0AtanP1 := by
  have hBridge1 : q11EdgeS002G008082E0AtanP1 = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e69ffb6568606623
  have hBridge2 : q11EdgeS002G008082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge10 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5062760920565801677449 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E0AtanP0 * (q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5062760920565801677449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5062760920565801677449 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E0AtanP0 * (q11EdgeS002G008082E0AtanDown ^ 2)) = q11EdgeS002G008082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0AtanDown ^ 2) 0 q11EdgeS002G008082E0AtanP0 q11EdgeS002G008082E0AtanP1 q11EdgeS002G008082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_502a538a5dd24c84 : q11EdgeS002G008082E0AtanP2 = N3.frac (25631548138808283642438616524364102235147601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanP2_exact : (q11EdgeS002G008082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G008082E0AtanP2 := by
  have hBridge1 : q11EdgeS002G008082E0AtanP2 = N3.frac (25631548138808283642438616524364102235147601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_502a538a5dd24c84
  have hBridge2 : q11EdgeS002G008082E0AtanP1 = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e69ffb6568606623
  have hBridge3 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge10 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5062760920565801677449 : Int) * (5062760920565801677449 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (25631548138808283642438616524364102235147601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E0AtanP1 * (q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (25631548138808283642438616524364102235147601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25631548138808283642438616524364102235147601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (25631548138808283642438616524364102235147601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E0AtanP1 * (q11EdgeS002G008082E0AtanDown ^ 2)) = q11EdgeS002G008082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0AtanDown ^ 2) 1 q11EdgeS002G008082E0AtanP1 q11EdgeS002G008082E0AtanP2 q11EdgeS002G008082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cdd2537e512340c9 : q11EdgeS002G008082E0AtanP3 = N3.frac (129766400250759686729766002019125161601489983997238362891908149849) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanP3_exact : (q11EdgeS002G008082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G008082E0AtanP3 := by
  have hBridge1 : q11EdgeS002G008082E0AtanP3 = N3.frac (129766400250759686729766002019125161601489983997238362891908149849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cdd2537e512340c9
  have hBridge2 : q11EdgeS002G008082E0AtanP2 = N3.frac (25631548138808283642438616524364102235147601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_502a538a5dd24c84
  have hBridge3 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge10 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25631548138808283642438616524364102235147601 : Int) * (5062760920565801677449 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (129766400250759686729766002019125161601489983997238362891908149849 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E0AtanP2 * (q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (129766400250759686729766002019125161601489983997238362891908149849) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129766400250759686729766002019125161601489983997238362891908149849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (129766400250759686729766002019125161601489983997238362891908149849 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E0AtanP2 * (q11EdgeS002G008082E0AtanDown ^ 2)) = q11EdgeS002G008082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0AtanDown ^ 2) 2 q11EdgeS002G008082E0AtanP2 q11EdgeS002G008082E0AtanP3 q11EdgeS002G008082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a810edd65f360f28 : q11EdgeS002G008082E0AtanP4 = N3.frac (656976259992046389225300080755355309846379442166250007777340397192757326932998256055201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanP4_exact : (q11EdgeS002G008082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G008082E0AtanP4 := by
  have hBridge1 : q11EdgeS002G008082E0AtanP4 = N3.frac (656976259992046389225300080755355309846379442166250007777340397192757326932998256055201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a810edd65f360f28
  have hBridge2 : q11EdgeS002G008082E0AtanP3 = N3.frac (129766400250759686729766002019125161601489983997238362891908149849) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cdd2537e512340c9
  have hBridge3 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge10 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129766400250759686729766002019125161601489983997238362891908149849 : Int) * (5062760920565801677449 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (656976259992046389225300080755355309846379442166250007777340397192757326932998256055201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E0AtanP3 * (q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (656976259992046389225300080755355309846379442166250007777340397192757326932998256055201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (656976259992046389225300080755355309846379442166250007777340397192757326932998256055201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (656976259992046389225300080755355309846379442166250007777340397192757326932998256055201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E0AtanP3 * (q11EdgeS002G008082E0AtanDown ^ 2)) = q11EdgeS002G008082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0AtanDown ^ 2) 3 q11EdgeS002G008082E0AtanP3 q11EdgeS002G008082E0AtanP4 q11EdgeS002G008082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3c3c802a713361c5 : q11EdgeS002G008082E0AtanP5 = N3.frac (3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanP5_exact : (q11EdgeS002G008082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G008082E0AtanP5 := by
  have hBridge1 : q11EdgeS002G008082E0AtanP5 = N3.frac (3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c3c802a713361c5
  have hBridge2 : q11EdgeS002G008082E0AtanP4 = N3.frac (656976259992046389225300080755355309846379442166250007777340397192757326932998256055201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a810edd65f360f28
  have hBridge3 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge10 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (656976259992046389225300080755355309846379442166250007777340397192757326932998256055201 : Int) * (5062760920565801677449 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E0AtanP4 * (q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E0AtanP4 * (q11EdgeS002G008082E0AtanDown ^ 2)) = q11EdgeS002G008082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0AtanDown ^ 2) 4 q11EdgeS002G008082E0AtanP4 q11EdgeS002G008082E0AtanP5 q11EdgeS002G008082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ff44e04422d11d5 : q11EdgeS002G008082E0AtanP6 = N3.frac (16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanP6_exact : (q11EdgeS002G008082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G008082E0AtanP6 := by
  have hBridge1 : q11EdgeS002G008082E0AtanP6 = N3.frac (16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ff44e04422d11d5
  have hBridge2 : q11EdgeS002G008082E0AtanP5 = N3.frac (3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_3c3c802a713361c5
  have hBridge3 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71153080893 : Int) * (71153080893 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5062760920565801677449 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G008082E0AtanDown ^ 2) = (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanDown) := pow_two q11EdgeS002G008082E0AtanDown
  have hBridge10 : (q11EdgeS002G008082E0AtanDown ^ 2) = N3.frac (5062760920565801677449) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3326113734827210240144628518542955288686516240591781317201828161179097994663581055356700705251944347340862249 : Int) * (5062760920565801677449 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G008082E0AtanP5 * (q11EdgeS002G008082E0AtanDown ^ 2)) = N3.frac (16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G008082E0AtanP5 * (q11EdgeS002G008082E0AtanDown ^ 2)) = q11EdgeS002G008082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G008082E0AtanDown ^ 2) 5 q11EdgeS002G008082E0AtanP5 q11EdgeS002G008082E0AtanP6 q11EdgeS002G008082E0AtanP5_exact hBridge19
def q11EdgeS002G008082E0AtanSeries : QI := ⟨((1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Rat) / (5005 * 2 ^ 520)), ((1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G008082E0AtanShifted : QI := ⟨((1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Rat) / (5005 * 2 ^ 520)), ((1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS002G008082E0AtanPositive : QI := ⟨((493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423 : Rat) / (95462799072265625 * 2 ^ 520)), ((493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS002G008082E0AtanValue : QI := ⟨((1656054821831 : Rat) / 1099511627776), ((1656054821833 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_055d3aac11b56157 : q11EdgeS002G008082E0AtanSeries.lo = N3.frac (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b905ceb7626cd2d6 : q11EdgeS002G008082E0AtanSeries.hi = N3.frac (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanSeries_exact : atser q11EdgeS002G008082E0AtanRatio = q11EdgeS002G008082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G008082E0AtanRatio q11EdgeS002G008082E0AtanDown q11EdgeS002G008082E0AtanUp q11EdgeS002G008082E0AtanH0 q11EdgeS002G008082E0AtanP6 q11EdgeS002G008082E0AtanSeries
    q11EdgeS002G008082E0AtanDown_exact q11EdgeS002G008082E0AtanUp_exact q11EdgeS002G008082E0AtanH0_exact q11EdgeS002G008082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E0AtanDown = N3.frac (71153080893) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G008082E0AtanUp = N3.frac (35576540447) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G008082E0AtanH0 = N3.frac (992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_577a250a5aa8da68
  have hBridge7 : q11EdgeS002G008082E0AtanP6 = N3.frac (16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ff44e04422d11d5
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71153080893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71153080893 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G008082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (71153080893 : Int) * (992781884166819205294362373730695634408624289999044412257543453045388446815714227020344936314826420972581844434875358331237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (70639489713226642820815739854915684672238798323146697958060630064001071356886142658749569610371777646715787712137828241714867749754641 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanH0) = N3.frac (70639489713226642820815739854915684672238798323146697958060630064001071356886142658749569610371777646715787712137828241714867749754641) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71153080893 : Int) * (16839318634040363686979434337639590313027980457514025066750350500688771580717727501409667202236181581806014749234762443066238722801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1198169400950876260846787422253451644222259085265918575256517413811611216499607943906932821972920018581680064486252161959130390800708556541293 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanP6) = N3.frac (1198169400950876260846787422253451644222259085265918575256517413811611216499607943906932821972920018581680064486252161959130390800708556541293) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1198169400950876260846787422253451644222259085265918575256517413811611216499607943906932821972920018581680064486252161959130390800708556541293 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1198169400950876260846787422253451644222259085265918575256517413811611216499607943906932821972920018581680064486252161959130390800708556541293 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanP6) / (13 : Rat)) = N3.frac (1198169400950876260846787422253451644222259085265918575256517413811611216499607943906932821972920018581680064486252161959130390800708556541293) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((70639489713226642820815739854915684672238798323146697958060630064001071356886142658749569610371777646715787712137828241714867749754641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1198169400950876260846787422253451644222259085265918575256517413811611216499607943906932821972920018581680064486252161959130390800708556541293 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanH0) - ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanP6) / (13 : Rat))) = N3.frac (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((70639489713226642820815739854915684672238798323146697958060630064001071356886142658749569610371777646715787712137828241714867749754641 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1198169400950876260846787422253451644222259085265918575256517413811611216499607943906932821972920018581680064486252161959130390800708556541293 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110172738983382373690672875579115031381629112549758270370715694440449748230261192966116070123449089356304318497974192425110307419071386289526423203908744114413 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanH0) + ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanP6) / (13 : Rat))) = N3.frac (1110172738983382373690672875579115031381629112549758270370715694440449748230261192966116070123449089356304318497974192425110307419071386289526423203908744114413) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((35576540447 : Int) * 1099511627776 - (71153080893 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G008082E0AtanUp - q11EdgeS002G008082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1110172738983382373690672875579115031381629112549758270370715694440449748230261192966116070123449089356304318497974192425110307419071386289526423203908744114413 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanH0) + ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G008082E0AtanUp - q11EdgeS002G008082E0AtanDown)) = N3.frac (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G008082E0AtanSeries.lo = N3.frac (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_055d3aac11b56157
  have hBridge52 : q11EdgeS002G008082E0AtanSeries.hi = N3.frac (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b905ceb7626cd2d6
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanH0) - ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanP6) / (13 : Rat))) = q11EdgeS002G008082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanH0) + ((q11EdgeS002G008082E0AtanDown * q11EdgeS002G008082E0AtanP6) / (13 : Rat))) + (q11EdgeS002G008082E0AtanUp - q11EdgeS002G008082E0AtanDown)) = q11EdgeS002G008082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_51eee8124f19603f : q11EdgeS002G008082E0AtanShifted.lo = N3.frac (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ec5303f6022c05bc : q11EdgeS002G008082E0AtanShifted.hi = N3.frac (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanShifted_exact : atanS q11EdgeS002G008082E0AtanReduced = q11EdgeS002G008082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G008082E0AtanReduced q11EdgeS002G008082E0AtanRatio q11EdgeS002G008082E0AtanIndex q11EdgeS002G008082E0AtanSeries q11EdgeS002G008082E0AtanShifted
    q11EdgeS002G008082E0AtanIndex_exact q11EdgeS002G008082E0AtanRatio_exact q11EdgeS002G008082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E0AtanSeries.lo = N3.frac (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_055d3aac11b56157
  have hBridge5 : q11EdgeS002G008082E0AtanSeries.hi = N3.frac (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b905ceb7626cd2d6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G008082E0AtanSeries.lo) = N3.frac (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G008082E0AtanSeries.hi) = N3.frac (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G008082E0AtanShifted.lo = N3.frac (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51eee8124f19603f
  have hBridge17 : q11EdgeS002G008082E0AtanShifted.hi = N3.frac (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec5303f6022c05bc
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G008082E0AtanSeries.lo) = q11EdgeS002G008082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G008082E0AtanSeries.hi) = q11EdgeS002G008082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G008082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bf86044489e58b2e : q11EdgeS002G008082E0AtanPositive.lo = N3.frac (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e67b06d7d0e3403 : q11EdgeS002G008082E0AtanPositive.hi = N3.frac (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G008082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G008082E0AtanPositive_exact : atanP q11EdgeS002G008082E0AtanMagnitude = q11EdgeS002G008082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G008082E0AtanMagnitude q11EdgeS002G008082E0AtanReduced q11EdgeS002G008082E0AtanShifted q11EdgeS002G008082E0AtanPositive
    q11EdgeS002G008082E0AtanReduced_exact q11EdgeS002G008082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E0AtanMagnitude = N3.frac (12028529102598681166601) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (1 : Int) * 778406414850000000000 < (12028529102598681166601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11250122687748681166600 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G008082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G008082E0AtanShifted.lo = N3.frac (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_51eee8124f19603f
  have hBridge24 : q11EdgeS002G008082E0AtanShifted.hi = N3.frac (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ec5303f6022c05bc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1110172738999006725185004416697179925516743909910030004074753875050499828813186178518908997052151221402137095813629126215372947566663103407801261071866726445293 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082E0AtanShifted.hi) = N3.frac (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1110172738983381451100234143404394179355313977391992219231220039683146800711852558025479365425332281018031399349559884531460653004906677759125506658320207318803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082E0AtanShifted.lo) = N3.frac (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G008082E0AtanPositive.lo = N3.frac (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf86044489e58b2e
  have hBridge46 : q11EdgeS002G008082E0AtanPositive.hi = N3.frac (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e67b06d7d0e3403
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G008082E0AtanShifted.hi) = q11EdgeS002G008082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G008082E0AtanShifted.lo) = q11EdgeS002G008082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G008082E0AtanValue_exact : atanI q11EdgeS002G008082E0AtanArgument = q11EdgeS002G008082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G008082E0AtanArgument q11EdgeS002G008082E0AtanMagnitude q11EdgeS002G008082E0AtanPositive q11EdgeS002G008082E0AtanValue
    q11EdgeS002G008082E0AtanMagnitude_exact q11EdgeS002G008082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E0AtanArgument = N3.frac (12028529102598681166601) (778406414850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (778406414850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 778406414849999999999 rfl
  have hInt7 : (0 : Int) * 778406414850000000000 ≤ (12028529102598681166601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12028529102598681166601 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G008082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G008082E0AtanPositive.lo = N3.frac (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf86044489e58b2e
  have hBridge10 : q11EdgeS002G008082E0AtanPositive.hi = N3.frac (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7e67b06d7d0e3403
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1656054821831 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 232153252062150466069210671788760418826121078977078946608994977786264289391225955304608845754494805850143719921795950765333854783137769390162706368692647928901416527748661248 rfl
  have hInt13 : (493522312739967515228628191988311897265289463962606998415977917849808085953066299426157283631821123339559136565849698230541332181716648708059058927781170524373269466676812423 : Int) * 1099511627776 < ((1656054821831 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 95513147788253335119109616863682256310764789831831838818282488160158703628881967639206490487328200280660037159372812342688792597105358454475479243003889671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS002G008082E0AtanPositive.lo) = N3.frac (1656054821831) 1099511627776 := root129_rdn_cert (1656054821831 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1656054821833 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 232172601987353229981108346153008420567382112061461586432956307621063876495267187916123197432495985945495245402455883922739089429943788472923535144042684607319828135344603135 rfl
  have hInt17 : (493522312740265543681895595667495285025835975922952146835827650145042692448663792493450235992147549115779252684621169097756788470207751496695557251000335823449251227254826361 : Int) * 1099511627776 ≤ (1656054821833 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 95493797863050571207211942499434254569503756747449198994321158325359116524840735027692138809327020185308511678712879185283557950299339371714650467653852992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS002G008082E0AtanPositive.hi) = N3.frac (1656054821833) 1099511627776 := root129_rup_cert (1656054821833 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G008082E0AtanValue.lo = N3.frac (1656054821831) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G008082E0AtanValue.hi = N3.frac (1656054821833) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656054821831 : Int) * 1099511627776 = (1656054821831 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G008082E0AtanPositive.lo) = q11EdgeS002G008082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656054821833 : Int) * 1099511627776 = (1656054821833 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G008082E0AtanPositive.hi) = q11EdgeS002G008082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G008082E0 : EV := ⟨⟨((-35819301049 : Rat) / 549755813888), ((-71638601785 : Rat) / 1099511627776)⟩, ⟨((1924853046701 : Rat) / 2199023255552), ((1924853046961 : Rat) / 2199023255552)⟩, ⟨((1656054821831 : Rat) / 1099511627776), ((1656054821833 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G008082E0AtU_exact : edge q11EdgeS002G008082E0U q11EdgeS002G008082Y = q11EdgeS002G008082E0 := by
  refine q11Edge082_exact q11EdgeS002G008082E0U q11EdgeS002G008082Y q11EdgeS002G008082E0LogArgument q11EdgeS002G008082E0AtanArgument q11EdgeS002G008082E0LogValue q11EdgeS002G008082E0AtanValue q11EdgeS002G008082E0
    q11EdgeS002G008082E0LogArgument_exact q11EdgeS002G008082E0AtanArgument_exact q11EdgeS002G008082E0LogValue_exact q11EdgeS002G008082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G008082E0U = N3.frac (12028529102598681166601) (5023108504669233245000) := rfl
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
  have hInt18 : (0 : Int) * 5023108504669233245000 ≤ (12028529102598681166601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12028529102598681166601 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G008082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1004621700933846649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1004621700933846648 rfl
  have hInt22 : (0 : Int) * 1004621700933846649 ≤ (155681282970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 155681282970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G008082E0LogValue.lo = N3.frac (1924853046701) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G008082E0LogValue.hi = N3.frac (1924853046961) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1924853046701 : Int) * (2199023255552 : Int) = (1924853046701 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.lo) = N3.frac (1924853046701) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1924853046961 : Int) * (2199023255552 : Int) = (1924853046961 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.hi) = N3.frac (1924853046961) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G008082E0AtanValue.lo = N3.frac (1656054821831) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G008082E0AtanValue.hi = N3.frac (1656054821833) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1924853046701 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-274170208851 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.lo) - (1 : Rat)) = N3.frac (-274170208851) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12028529102598681166601 : Int) * (-274170208851 : Int) * (11045932416928675883351529226240000 : Int) = (-3297864336229812022284156495785451 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3297864336229812022284156495785451) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (155681282970000000 : Int) * (1656054821831 : Int) * (8629634700725528033868382208 : Int) = (2014193276025819097797421875 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G008082Y * q11EdgeS002G008082E0AtanValue.lo) = N3.frac (2014193276025819097797421875) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3297864336229812022284156495785451 : Int) * 8629634700725528033868382208 + (2014193276025819097797421875 : Int) * 11045932416928675883351529226240000) * (11045932416928675883351529226240000 : Int) = (-719696942916763577103456495785451 : Int) * 11045932416928675883351529226240000 * 8629634700725528033868382208 := rfl
  have hBridge57 : ((q11EdgeS002G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E0AtanValue.lo)) = N3.frac (-719696942916763577103456495785451) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1924853046961 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-274170208591 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.hi) - (1 : Rat)) = N3.frac (-274170208591) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5023108504669233245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12028529102598681166601 : Int) * (-274170208591 : Int) * (11045932416928675883351529226240000 : Int) = (-3297864333102394455608499392469191 : Int) * 5023108504669233245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.hi) - (1 : Rat))) = N3.frac (-3297864333102394455608499392469191) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1004621700933846649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (155681282970000000 : Int) * (1656054821833 : Int) * (8629634700725528033868382208 : Int) = (2014193276028251617843828125 : Int) * 1004621700933846649 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G008082Y * q11EdgeS002G008082E0AtanValue.hi) = N3.frac (2014193276028251617843828125) (8629634700725528033868382208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8629634700725528033868382208 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11045932416928675883351529226240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-3297864333102394455608499392469191 : Int) * 8629634700725528033868382208 + (2014193276028251617843828125 : Int) * 11045932416928675883351529226240000) * (11045932416928675883351529226240000 : Int) = (-719696939786232384768399392469191 : Int) * 11045932416928675883351529226240000 * 8629634700725528033868382208 := rfl
  have hBridge77 : ((q11EdgeS002G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E0AtanValue.hi)) = N3.frac (-719696939786232384768399392469191) (11045932416928675883351529226240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11045932416928675883351529226240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-71638602098 : Int) * 11045932416928675883351529226240000 ≤ (-719696942916763577103456495785451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5931176914658930061363067983233024 rfl
  have hInt80 : (-719696942916763577103456495785451 : Int) * 1099511627776 < ((-71638602098 : Int)+1) * 11045932416928675883351529226240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5114755502269745821988461243006975 rfl
  have hBridge81 : (rdn ((q11EdgeS002G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E0AtanValue.lo))) = N3.frac (-71638602098) 1099511627776 := root129_rdn_cert (-71638602098 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11045932416928675883351529226240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-71638601785 : Int)-1) * 11045932416928675883351529226240000 < (-719696939786232384768399392469191 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1655709920772824512858389724790783 rfl
  have hInt84 : (-719696939786232384768399392469191 : Int) * 1099511627776 ≤ (-71638601785 : Int) * 11045932416928675883351529226240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9390222496155851370493139501449216 rfl
  have hBridge85 : (rup ((q11EdgeS002G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E0AtanValue.hi))) = N3.frac (-71638601785) 1099511627776 := root129_rup_cert (-71638601785 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G008082E0.g.lo = N3.frac (-35819301049) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-71638602098 : Int) * 549755813888 = (-35819301049 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E0AtanValue.lo))) = q11EdgeS002G008082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G008082E0.g.hi = N3.frac (-71638601785) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-71638601785 : Int) * 1099511627776 = (-71638601785 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G008082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS002G008082Y * q11EdgeS002G008082E0AtanValue.hi))) = q11EdgeS002G008082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G008082E0.l.lo = N3.frac (1924853046701) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1924853046701 : Int) * 2199023255552 = (1924853046701 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.lo) = q11EdgeS002G008082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G008082E0.l.hi = N3.frac (1924853046961) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1924853046961 : Int) * 2199023255552 = (1924853046961 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G008082E0LogValue.hi) = q11EdgeS002G008082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G008082E0.a.lo = N3.frac (1656054821831) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1656054821831 : Int) * 1099511627776 = (1656054821831 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G008082E0AtanValue.lo = q11EdgeS002G008082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G008082E0.a.hi = N3.frac (1656054821833) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1656054821833 : Int) * 1099511627776 = (1656054821833 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G008082E0AtanValue.hi = q11EdgeS002G008082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G008082E0_exact : edge (q11EdgeS002G008082X) q11EdgeS002G008082Y = q11EdgeS002G008082E0 := by
  rw [q11EdgeS002G008082E0U_exact]
  exact q11EdgeS002G008082E0AtU_exact

end Li2Lean.P0.Q11Data
end
