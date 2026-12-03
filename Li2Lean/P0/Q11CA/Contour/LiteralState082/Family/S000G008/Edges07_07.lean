/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G008.Coordinates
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
def q11EdgeS000G008082P07U : Rat := ((800841124293127740563 : Rat) / 625026565014799450625)
def q11EdgeS000G008082P07LogArgument : Rat := ((641433574855399498931132060411569435556969 : Rat) / 390658206974199324576280729988801812890625)
def q11EdgeS000G008082P07AtanArgument : Rat := ((800841124293127740563 : Rat) / 9331050118750000000)
theorem q11EdgeS000G008082P07U_exact : q11EdgeS000G008082X - pinnedEdge 7 = q11EdgeS000G008082P07U := by
  have hBridge1 : q11EdgeS000G008082X = N3.frac (12031968079478216980129) (5000212520118395605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000212520118395605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625026565014799450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031968079478216980129 : Int) * 32 - (36 : Int) * 5000212520118395605000) * (625026565014799450625 : Int) = (800841124293127740563 : Int) * 5000212520118395605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G008082X - pinnedEdge 7) = N3.frac (800841124293127740563) (625026565014799450625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G008082P07U = N3.frac (800841124293127740563) (625026565014799450625) := rfl
  have hInt9 : (625026565014799450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625026565014799450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800841124293127740563 : Int) * 625026565014799450625 = (800841124293127740563 : Int) * 625026565014799450625 := rfl
  have hBridge12 : (q11EdgeS000G008082X - pinnedEdge 7) = q11EdgeS000G008082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G008082P07LogArgument_exact : q11EdgeS000G008082P07U ^ 2 + q11EdgeS000G008082Y ^ 2 = q11EdgeS000G008082P07LogArgument := by
  have hBridge1 : q11EdgeS000G008082P07U = N3.frac (800841124293127740563) (625026565014799450625) := rfl
  have hInt2 : (625026565014799450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625026565014799450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800841124293127740563 : Int) * (800841124293127740563 : Int) * (390658206974199324576280729988801812890625 : Int) = (641346506359080874542030497911569435556969 : Int) * 625026565014799450625 * 625026565014799450625 := rfl
  have hBridge6 : (q11EdgeS000G008082P07U * q11EdgeS000G008082P07U) = N3.frac (641346506359080874542030497911569435556969) (390658206974199324576280729988801812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07U ^ 2) = (q11EdgeS000G008082P07U * q11EdgeS000G008082P07U) := pow_two q11EdgeS000G008082P07U
  have hBridge8 : (q11EdgeS000G008082P07U ^ 2) = N3.frac (641346506359080874542030497911569435556969) (390658206974199324576280729988801812890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt10 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14929680190000000 : Int) * (14929680190000000 : Int) * (1000085009853950270915278668771332641 : Int) = (222895350575678436100000000000000 : Int) * 1000042504023679121 * 1000042504023679121 := rfl
  have hBridge14 : (q11EdgeS000G008082Y * q11EdgeS000G008082Y) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G008082Y ^ 2) = (q11EdgeS000G008082Y * q11EdgeS000G008082Y) := pow_two q11EdgeS000G008082Y
  have hBridge16 : (q11EdgeS000G008082Y ^ 2) = N3.frac (222895350575678436100000000000000) (1000085009853950270915278668771332641) := hBridge15.trans hBridge14
  have hInt17 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000085009853950270915278668771332641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641346506359080874542030497911569435556969 : Int) * 1000085009853950270915278668771332641 + (222895350575678436100000000000000 : Int) * 390658206974199324576280729988801812890625) * (390658206974199324576280729988801812890625 : Int) = (641433574855399498931132060411569435556969 : Int) * 390658206974199324576280729988801812890625 * 1000085009853950270915278668771332641 := rfl
  have hBridge21 : ((q11EdgeS000G008082P07U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = N3.frac (641433574855399498931132060411569435556969) (390658206974199324576280729988801812890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G008082P07LogArgument = N3.frac (641433574855399498931132060411569435556969) (390658206974199324576280729988801812890625) := rfl
  have hInt23 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641433574855399498931132060411569435556969 : Int) * 390658206974199324576280729988801812890625 = (641433574855399498931132060411569435556969 : Int) * 390658206974199324576280729988801812890625 := rfl
  have hBridge26 : ((q11EdgeS000G008082P07U ^ 2) + (q11EdgeS000G008082Y ^ 2)) = q11EdgeS000G008082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G008082P07AtanArgument_exact : q11EdgeS000G008082P07U / q11EdgeS000G008082Y = q11EdgeS000G008082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G008082P07U = N3.frac (800841124293127740563) (625026565014799450625) := rfl
  have hBridge2 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
  have hInt3 : (625026565014799450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9331050118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14929680190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800841124293127740563 : Int) * 1000042504023679121 * (9331050118750000000 : Int) = (800841124293127740563 : Int) * 625026565014799450625 * (14929680190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G008082P07U / q11EdgeS000G008082Y) = N3.frac (800841124293127740563) (9331050118750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G008082P07AtanArgument = N3.frac (800841124293127740563) (9331050118750000000) := rfl
  have hInt10 : (9331050118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9331050118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800841124293127740563 : Int) * 9331050118750000000 = (800841124293127740563 : Int) * 9331050118750000000 := rfl
  have hBridge13 : (q11EdgeS000G008082P07U / q11EdgeS000G008082Y) = q11EdgeS000G008082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G008082P07LogK : Int := 1
def q11EdgeS000G008082P07LogDown : Rat := ((902660767659 : Rat) / 1099511627776)
def q11EdgeS000G008082P07LogUp : Rat := ((225665191915 : Rat) / 274877906944)
def q11EdgeS000G008082P07LogY : Rat := ((-196850860117 : Rat) / 2002172395435)
theorem q11EdgeS000G008082P07LogK_exact : logRed q11EdgeS000G008082P07LogArgument = q11EdgeS000G008082P07LogK := by
  have hBridge1 : q11EdgeS000G008082P07LogArgument = N3.frac (641433574855399498931132060411569435556969) (390658206974199324576280729988801812890625) := rfl
  have hInt2 : (390658206974199324576280729988801812890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-76643799020518588634248540695952375692746 : Int) * 641433574855399498931132060411569435556969 + (125843781388872394730311122424441673499611 : Int) * 390658206974199324576280729988801812890625 = 1 := rfl
  have hBridge4 : q11EdgeS000G008082P07LogArgument.num = (641433574855399498931132060411569435556969 : Int) ∧ q11EdgeS000G008082P07LogArgument.den = (390658206974199324576280729988801812890625 : Nat) := N3.canonical hInt2 (-76643799020518588634248540695952375692746) (125843781388872394730311122424441673499611) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641433574855399498931132060411569435556969 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641433574855399498931132060411569435556969 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641433574855399498931132060411569435556969 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390658206974199324576280729988801812890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390658206974199324576280729988801812890625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390658206974199324576280729988801812890625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641433574855399498931132060411569435556969 : Int) * 1 * (390658206974199324576280729988801812890625 : Int) = (641433574855399498931132060411569435556969 : Int) * 390658206974199324576280729988801812890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G008082P07LogArgument / pow2z (0 : Int)) = N3.frac (641433574855399498931132060411569435556969) (390658206974199324576280729988801812890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390658206974199324576280729988801812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390658206974199324576280729988801812890624 rfl
  have hInt41 : (4 : Int) * 390658206974199324576280729988801812890625 < (641433574855399498931132060411569435556969 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361667896669401198488273261279501055108406 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G008082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G008082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G008082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641433574855399498931132060411569435556969 : Int) - (Nat.log2 390658206974199324576280729988801812890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G008082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G008082P07LogDown_exact : rdn (q11EdgeS000G008082P07LogArgument / pow2z q11EdgeS000G008082P07LogK) = q11EdgeS000G008082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogArgument = N3.frac (641433574855399498931132060411569435556969) (390658206974199324576280729988801812890625) := rfl
  have hInt10 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781316413948398649152561459977603625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641433574855399498931132060411569435556969 : Int) * 1 * (781316413948398649152561459977603625781250 : Int) = (641433574855399498931132060411569435556969 : Int) * 390658206974199324576280729988801812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P07LogArgument / pow2z q11EdgeS000G008082P07LogK) = N3.frac (641433574855399498931132060411569435556969) (781316413948398649152561459977603625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781316413948398649152561459977603625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902660767659 : Int) * 781316413948398649152561459977603625781250 ≤ (641433574855399498931132060411569435556969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200507034734046595983984797167629762177194 rfl
  have hInt18 : (641433574855399498931132060411569435556969 : Int) * 1099511627776 < ((902660767659 : Int)+1) * 781316413948398649152561459977603625781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 580809379214352053168576662809973863604055 rfl
  have hBridge19 : (rdn (q11EdgeS000G008082P07LogArgument / pow2z q11EdgeS000G008082P07LogK)) = N3.frac (902660767659) 1099511627776 := root129_rdn_cert (902660767659 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P07LogDown = N3.frac (902660767659) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902660767659 : Int) * 1099511627776 = (902660767659 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G008082P07LogArgument / pow2z q11EdgeS000G008082P07LogK)) = q11EdgeS000G008082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P07LogUp_exact : rup (q11EdgeS000G008082P07LogArgument / pow2z q11EdgeS000G008082P07LogK) = q11EdgeS000G008082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G008082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G008082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G008082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogArgument = N3.frac (641433574855399498931132060411569435556969) (390658206974199324576280729988801812890625) := rfl
  have hInt10 : (390658206974199324576280729988801812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781316413948398649152561459977603625781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641433574855399498931132060411569435556969 : Int) * 1 * (781316413948398649152561459977603625781250 : Int) = (641433574855399498931132060411569435556969 : Int) * 390658206974199324576280729988801812890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P07LogArgument / pow2z q11EdgeS000G008082P07LogK) = N3.frac (641433574855399498931132060411569435556969) (781316413948398649152561459977603625781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781316413948398649152561459977603625781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902660767660 : Int)-1) * 781316413948398649152561459977603625781250 < (641433574855399498931132060411569435556969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200507034734046595983984797167629762177193 rfl
  have hInt18 : (641433574855399498931132060411569435556969 : Int) * 1099511627776 ≤ (902660767660 : Int) * 781316413948398649152561459977603625781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 580809379214352053168576662809973863604056 rfl
  have hBridge19 : (rup (q11EdgeS000G008082P07LogArgument / pow2z q11EdgeS000G008082P07LogK)) = N3.frac (902660767660) 1099511627776 := root129_rup_cert (902660767660 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G008082P07LogUp = N3.frac (225665191915) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902660767660 : Int) * 274877906944 = (225665191915 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G008082P07LogArgument / pow2z q11EdgeS000G008082P07LogK)) = q11EdgeS000G008082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G008082P07LogY_exact : logCoordinate q11EdgeS000G008082P07LogDown = q11EdgeS000G008082P07LogY := by
  have hBridge1 : q11EdgeS000G008082P07LogDown = N3.frac (902660767659) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902660767659 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-196850860117 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G008082P07LogDown - (1 : Rat)) = N3.frac (-196850860117) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902660767659 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2002172395435 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G008082P07LogDown + (1 : Rat)) = N3.frac (2002172395435) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-196850860117 : Int) * 1099511627776 * (2002172395435 : Int) = (-196850860117 : Int) * 1099511627776 * (2002172395435 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G008082P07LogDown - (1 : Rat)) / (q11EdgeS000G008082P07LogDown + (1 : Rat))) = N3.frac (-196850860117) (2002172395435) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G008082P07LogDown = ((q11EdgeS000G008082P07LogDown - (1 : Rat)) / (q11EdgeS000G008082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G008082P07LogDown = N3.frac (-196850860117) (2002172395435) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt23 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-196850860117 : Int) * 2002172395435 = (-196850860117 : Int) * 2002172395435 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G008082P07LogDown = q11EdgeS000G008082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G008082P07LogH0 : Rat := ((719702815554771072595781913454177915223881146464515679398775279559357736685393874785970856653116547559936018618084476445667612 : Rat) / 717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125)
def q11EdgeS000G008082P07LogH1 : Rat := ((60000208443235559010476070411369701150165892313505788754950077847946349644708296668894555100406759783 : Rat) / 178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125)
def q11EdgeS000G008082P07LogH2 : Rat := ((8990481951807609142570089354275758039499544859782581606640153469454476098272 : Rat) / 44641836298984980919621370037465646151754723158404206979202560962069894328125)
def q11EdgeS000G008082P07LogH3 : Rat := ((1602948991857081905144991529902130260251816850940223 : Rat) / 11136253589449768884532921108121331283572505730233125)
def q11EdgeS000G008082P07LogH4 : Rat := ((44444389661620410408514676 : Rat) / 396860735803150674875083275)
def q11EdgeS000G008082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P07LogP1 : Rat := ((38750261128802701253689 : Rat) / 4008694301041926008839225)
def q11EdgeS000G008082P07LogP2 : Rat := ((1501582737550397598761087775905057892336108721 : Rat) / 16069629999206015706396711555730636772831898600625)
def q11EdgeS000G008082P07LogP3 : Rat := ((58186723186580320358165785410995680214889885538962415743310506321769 : Rat) / 64418234197669525136538773502836430233412298929876200547189842658109515625)
def q11EdgeS000G008082P07LogP4 : Rat := ((2254750717709346234874741500003490336264877797035080072278191181727850915135121336332255841 : Rat) / 258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625)
def q11EdgeS000G008082P07LogP5 : Rat := ((87372179091592471835421318253680190297621140900914350566427461412591329987685889545625875449562283436620193047449 : Rat) / 1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625)
def q11EdgeS000G008082P07LogP6 : Rat := ((3385694755191723870675922632529867436073297396013676842247113303934140354721409975805295308334351945258503529747283432594592513763289361 : Rat) / 4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625)
theorem q11EdgeS000G008082P07LogH6_exact : hsum (q11EdgeS000G008082P07LogY ^ 2) 6 0 = q11EdgeS000G008082P07LogH6 := by
  have hBridge1 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt2 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge6 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge8 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G008082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G008082P07LogH5_exact : hsum (q11EdgeS000G008082P07LogY ^ 2) 5 1 = q11EdgeS000G008082P07LogH5 := by
  have hBridge1 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt2 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge6 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge8 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38750261128802701253689 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4008694301041926008839225 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH6)) = q11EdgeS000G008082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 5 0 q11EdgeS000G008082P07LogH6 q11EdgeS000G008082P07LogH5 q11EdgeS000G008082P07LogH6_exact hBridge32
theorem q11EdgeS000G008082P07LogH4_exact : hsum (q11EdgeS000G008082P07LogY ^ 2) 4 2 = q11EdgeS000G008082P07LogH4 := by
  have hBridge1 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt2 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge6 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge8 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogH4 = N3.frac (44444389661620410408514676) (396860735803150674875083275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44095637311461186097231475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38750261128802701253689 : Int) * (1 : Int) * (44095637311461186097231475 : Int) = (38750261128802701253689 : Int) * 4008694301041926008839225 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH5) = N3.frac (38750261128802701253689) (44095637311461186097231475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44095637311461186097231475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396860735803150674875083275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44095637311461186097231475 + (38750261128802701253689 : Int) * 9) * (396860735803150674875083275 : Int) = (44444389661620410408514676 : Int) * 9 * 44095637311461186097231475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH5)) = N3.frac (44444389661620410408514676) (396860735803150674875083275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396860735803150674875083275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396860735803150674875083275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44444389661620410408514676 : Int) * 396860735803150674875083275 = (44444389661620410408514676 : Int) * 396860735803150674875083275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH5)) = q11EdgeS000G008082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 4 1 q11EdgeS000G008082P07LogH5 q11EdgeS000G008082P07LogH4 q11EdgeS000G008082P07LogH5_exact hBridge32
theorem q11EdgeS000G008082P07LogH3_exact : hsum (q11EdgeS000G008082P07LogY ^ 2) 3 3 = q11EdgeS000G008082P07LogH3 := by
  have hBridge1 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt2 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge6 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge8 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogH3 = N3.frac (1602948991857081905144991529902130260251816850940223) (11136253589449768884532921108121331283572505730233125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P07LogH4 = N3.frac (44444389661620410408514676) (396860735803150674875083275) := rfl
  have hInt19 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396860735803150674875083275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1590893369921395554933274444017333040510357961461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38750261128802701253689 : Int) * (44444389661620410408514676 : Int) * (1590893369921395554933274444017333040510357961461875 : Int) = (1722231705098050030245297983542459963065555639764 : Int) * 4008694301041926008839225 * 396860735803150674875083275 := rfl
  have hBridge23 : ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH4) = N3.frac (1722231705098050030245297983542459963065555639764) (1590893369921395554933274444017333040510357961461875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1590893369921395554933274444017333040510357961461875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11136253589449768884532921108121331283572505730233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1590893369921395554933274444017333040510357961461875 + (1722231705098050030245297983542459963065555639764 : Int) * 7) * (11136253589449768884532921108121331283572505730233125 : Int) = (1602948991857081905144991529902130260251816850940223 : Int) * 7 * 1590893369921395554933274444017333040510357961461875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH4)) = N3.frac (1602948991857081905144991529902130260251816850940223) (11136253589449768884532921108121331283572505730233125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11136253589449768884532921108121331283572505730233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11136253589449768884532921108121331283572505730233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1602948991857081905144991529902130260251816850940223 : Int) * 11136253589449768884532921108121331283572505730233125 = (1602948991857081905144991529902130260251816850940223 : Int) * 11136253589449768884532921108121331283572505730233125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH4)) = q11EdgeS000G008082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 3 2 q11EdgeS000G008082P07LogH4 q11EdgeS000G008082P07LogH3 q11EdgeS000G008082P07LogH4_exact hBridge32
theorem q11EdgeS000G008082P07LogH2_exact : hsum (q11EdgeS000G008082P07LogY ^ 2) 2 4 = q11EdgeS000G008082P07LogH2 := by
  have hBridge1 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt2 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge6 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge8 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogH2 = N3.frac (8990481951807609142570089354275758039499544859782581606640153469454476098272) (44641836298984980919621370037465646151754723158404206979202560962069894328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P07LogH3 = N3.frac (1602948991857081905144991529902130260251816850940223) (11136253589449768884532921108121331283572505730233125) := rfl
  have hInt19 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11136253589449768884532921108121331283572505730233125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44641836298984980919621370037465646151754723158404206979202560962069894328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38750261128802701253689 : Int) * (1602948991857081905144991529902130260251816850940223 : Int) * (44641836298984980919621370037465646151754723158404206979202560962069894328125 : Int) = (62114692010612958645815346782628809148600228101740210799641277040497232647 : Int) * 4008694301041926008839225 * 11136253589449768884532921108121331283572505730233125 := rfl
  have hBridge23 : ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH3) = N3.frac (62114692010612958645815346782628809148600228101740210799641277040497232647) (44641836298984980919621370037465646151754723158404206979202560962069894328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44641836298984980919621370037465646151754723158404206979202560962069894328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (44641836298984980919621370037465646151754723158404206979202560962069894328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44641836298984980919621370037465646151754723158404206979202560962069894328125 + (62114692010612958645815346782628809148600228101740210799641277040497232647 : Int) * 5) * (44641836298984980919621370037465646151754723158404206979202560962069894328125 : Int) = (8990481951807609142570089354275758039499544859782581606640153469454476098272 : Int) * 5 * 44641836298984980919621370037465646151754723158404206979202560962069894328125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH3)) = N3.frac (8990481951807609142570089354275758039499544859782581606640153469454476098272) (44641836298984980919621370037465646151754723158404206979202560962069894328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (44641836298984980919621370037465646151754723158404206979202560962069894328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44641836298984980919621370037465646151754723158404206979202560962069894328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8990481951807609142570089354275758039499544859782581606640153469454476098272 : Int) * 44641836298984980919621370037465646151754723158404206979202560962069894328125 = (8990481951807609142570089354275758039499544859782581606640153469454476098272 : Int) * 44641836298984980919621370037465646151754723158404206979202560962069894328125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH3)) = q11EdgeS000G008082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 2 3 q11EdgeS000G008082P07LogH3 q11EdgeS000G008082P07LogH2 q11EdgeS000G008082P07LogH3_exact hBridge32
theorem q11EdgeS000G008082P07LogH1_exact : hsum (q11EdgeS000G008082P07LogY ^ 2) 1 5 = q11EdgeS000G008082P07LogH1 := by
  have hBridge1 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt2 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge6 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge8 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogH1 = N3.frac (60000208443235559010476070411369701150165892313505788754950077847946349644708296668894555100406759783) (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P07LogH2 = N3.frac (8990481951807609142570089354275758039499544859782581606640153469454476098272) (44641836298984980919621370037465646151754723158404206979202560962069894328125) := rfl
  have hInt19 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44641836298984980919621370037465646151754723158404206979202560962069894328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38750261128802701253689 : Int) * (8990481951807609142570089354275758039499544859782581606640153469454476098272 : Int) * (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 : Int) = (348383523306332637025935439058949236414982605204652288004368099642971123553493060501811619566525408 : Int) * 4008694301041926008839225 * 44641836298984980919621370037465646151754723158404206979202560962069894328125 := rfl
  have hBridge23 : ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH2) = N3.frac (348383523306332637025935439058949236414982605204652288004368099642971123553493060501811619566525408) (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 + (348383523306332637025935439058949236414982605204652288004368099642971123553493060501811619566525408 : Int) * 3) * (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 : Int) = (60000208443235559010476070411369701150165892313505788754950077847946349644708296668894555100406759783 : Int) * 3 * 178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH2)) = N3.frac (60000208443235559010476070411369701150165892313505788754950077847946349644708296668894555100406759783) (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60000208443235559010476070411369701150165892313505788754950077847946349644708296668894555100406759783 : Int) * 178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 = (60000208443235559010476070411369701150165892313505788754950077847946349644708296668894555100406759783 : Int) * 178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH2)) = q11EdgeS000G008082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 1 4 q11EdgeS000G008082P07LogH2 q11EdgeS000G008082P07LogH1 q11EdgeS000G008082P07LogH2_exact hBridge32
theorem q11EdgeS000G008082P07LogH0_exact : hsum (q11EdgeS000G008082P07LogY ^ 2) 0 6 = q11EdgeS000G008082P07LogH0 := by
  have hBridge1 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt2 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge6 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge8 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G008082P07LogH0 = N3.frac (719702815554771072595781913454177915223881146464515679398775279559357736685393874785970856653116547559936018618084476445667612) (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G008082P07LogH1 = N3.frac (60000208443235559010476070411369701150165892313505788754950077847946349644708296668894555100406759783) (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125) := rfl
  have hInt19 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38750261128802701253689 : Int) * (60000208443235559010476070411369701150165892313505788754950077847946349644708296668894555100406759783 : Int) * (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 : Int) = (2325023744957970519409987522245144181720190964740384782404299984472206553159991201281575054698967602516461010575664365589487 : Int) * 4008694301041926008839225 * 178955474759787679120350404916932255741252729124903409400837129244910135563464410825178230442520703125 := rfl
  have hBridge23 : ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH1) = N3.frac (2325023744957970519409987522245144181720190964740384782404299984472206553159991201281575054698967602516461010575664365589487) (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 + (2325023744957970519409987522245144181720190964740384782404299984472206553159991201281575054698967602516461010575664365589487 : Int) * 1) * (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 : Int) = (719702815554771072595781913454177915223881146464515679398775279559357736685393874785970856653116547559936018618084476445667612 : Int) * 1 * 717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH1)) = N3.frac (719702815554771072595781913454177915223881146464515679398775279559357736685393874785970856653116547559936018618084476445667612) (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (719702815554771072595781913454177915223881146464515679398775279559357736685393874785970856653116547559936018618084476445667612 : Int) * 717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 = (719702815554771072595781913454177915223881146464515679398775279559357736685393874785970856653116547559936018618084476445667612 : Int) * 717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G008082P07LogY ^ 2) * q11EdgeS000G008082P07LogH1)) = q11EdgeS000G008082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 0 5 q11EdgeS000G008082P07LogH1 q11EdgeS000G008082P07LogH0 q11EdgeS000G008082P07LogH1_exact hBridge32
theorem q11EdgeS000G008082P07LogP0_exact : (q11EdgeS000G008082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P07LogP0 := by
  have hBridge1 : q11EdgeS000G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G008082P07LogP1_exact : (q11EdgeS000G008082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P07LogP1 := by
  have hBridge1 : q11EdgeS000G008082P07LogP1 = N3.frac (38750261128802701253689) (4008694301041926008839225) := rfl
  have hBridge2 : q11EdgeS000G008082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt4 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge8 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge10 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38750261128802701253689 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 1 * 4008694301041926008839225 := rfl
  have hBridge15 : (q11EdgeS000G008082P07LogP0 * (q11EdgeS000G008082P07LogY ^ 2)) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38750261128802701253689 : Int) * 4008694301041926008839225 = (38750261128802701253689 : Int) * 4008694301041926008839225 := rfl
  have hBridge19 : (q11EdgeS000G008082P07LogP0 * (q11EdgeS000G008082P07LogY ^ 2)) = q11EdgeS000G008082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 0 q11EdgeS000G008082P07LogP0 q11EdgeS000G008082P07LogP1 q11EdgeS000G008082P07LogP0_exact hBridge19
theorem q11EdgeS000G008082P07LogP2_exact : (q11EdgeS000G008082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P07LogP2 := by
  have hBridge1 : q11EdgeS000G008082P07LogP2 = N3.frac (1501582737550397598761087775905057892336108721) (16069629999206015706396711555730636772831898600625) := rfl
  have hBridge2 : q11EdgeS000G008082P07LogP1 = N3.frac (38750261128802701253689) (4008694301041926008839225) := rfl
  have hBridge3 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt4 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge8 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge10 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge9.trans hBridge8
  have hInt11 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16069629999206015706396711555730636772831898600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38750261128802701253689 : Int) * (38750261128802701253689 : Int) * (16069629999206015706396711555730636772831898600625 : Int) = (1501582737550397598761087775905057892336108721 : Int) * 4008694301041926008839225 * 4008694301041926008839225 := rfl
  have hBridge15 : (q11EdgeS000G008082P07LogP1 * (q11EdgeS000G008082P07LogY ^ 2)) = N3.frac (1501582737550397598761087775905057892336108721) (16069629999206015706396711555730636772831898600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16069629999206015706396711555730636772831898600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16069629999206015706396711555730636772831898600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1501582737550397598761087775905057892336108721 : Int) * 16069629999206015706396711555730636772831898600625 = (1501582737550397598761087775905057892336108721 : Int) * 16069629999206015706396711555730636772831898600625 := rfl
  have hBridge19 : (q11EdgeS000G008082P07LogP1 * (q11EdgeS000G008082P07LogY ^ 2)) = q11EdgeS000G008082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 1 q11EdgeS000G008082P07LogP1 q11EdgeS000G008082P07LogP2 q11EdgeS000G008082P07LogP1_exact hBridge19
theorem q11EdgeS000G008082P07LogP3_exact : (q11EdgeS000G008082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P07LogP3 := by
  have hBridge1 : q11EdgeS000G008082P07LogP3 = N3.frac (58186723186580320358165785410995680214889885538962415743310506321769) (64418234197669525136538773502836430233412298929876200547189842658109515625) := rfl
  have hBridge2 : q11EdgeS000G008082P07LogP2 = N3.frac (1501582737550397598761087775905057892336108721) (16069629999206015706396711555730636772831898600625) := rfl
  have hBridge3 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt4 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge8 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge10 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge9.trans hBridge8
  have hInt11 : (16069629999206015706396711555730636772831898600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64418234197669525136538773502836430233412298929876200547189842658109515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1501582737550397598761087775905057892336108721 : Int) * (38750261128802701253689 : Int) * (64418234197669525136538773502836430233412298929876200547189842658109515625 : Int) = (58186723186580320358165785410995680214889885538962415743310506321769 : Int) * 16069629999206015706396711555730636772831898600625 * 4008694301041926008839225 := rfl
  have hBridge15 : (q11EdgeS000G008082P07LogP2 * (q11EdgeS000G008082P07LogY ^ 2)) = N3.frac (58186723186580320358165785410995680214889885538962415743310506321769) (64418234197669525136538773502836430233412298929876200547189842658109515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64418234197669525136538773502836430233412298929876200547189842658109515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64418234197669525136538773502836430233412298929876200547189842658109515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58186723186580320358165785410995680214889885538962415743310506321769 : Int) * 64418234197669525136538773502836430233412298929876200547189842658109515625 = (58186723186580320358165785410995680214889885538962415743310506321769 : Int) * 64418234197669525136538773502836430233412298929876200547189842658109515625 := rfl
  have hBridge19 : (q11EdgeS000G008082P07LogP2 * (q11EdgeS000G008082P07LogY ^ 2)) = q11EdgeS000G008082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 2 q11EdgeS000G008082P07LogP2 q11EdgeS000G008082P07LogP3 q11EdgeS000G008082P07LogP2_exact hBridge19
theorem q11EdgeS000G008082P07LogP4_exact : (q11EdgeS000G008082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P07LogP4 := by
  have hBridge1 : q11EdgeS000G008082P07LogP4 = N3.frac (2254750717709346234874741500003490336264877797035080072278191181727850915135121336332255841) (258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625) := rfl
  have hBridge2 : q11EdgeS000G008082P07LogP3 = N3.frac (58186723186580320358165785410995680214889885538962415743310506321769) (64418234197669525136538773502836430233412298929876200547189842658109515625) := rfl
  have hBridge3 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt4 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge8 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge10 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge9.trans hBridge8
  have hInt11 : (64418234197669525136538773502836430233412298929876200547189842658109515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58186723186580320358165785410995680214889885538962415743310506321769 : Int) * (38750261128802701253689 : Int) * (258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625 : Int) = (2254750717709346234874741500003490336264877797035080072278191181727850915135121336332255841 : Int) * 64418234197669525136538773502836430233412298929876200547189842658109515625 * 4008694301041926008839225 := rfl
  have hBridge15 : (q11EdgeS000G008082P07LogP3 * (q11EdgeS000G008082P07LogY ^ 2)) = N3.frac (2254750717709346234874741500003490336264877797035080072278191181727850915135121336332255841) (258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2254750717709346234874741500003490336264877797035080072278191181727850915135121336332255841 : Int) * 258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625 = (2254750717709346234874741500003490336264877797035080072278191181727850915135121336332255841 : Int) * 258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625 := rfl
  have hBridge19 : (q11EdgeS000G008082P07LogP3 * (q11EdgeS000G008082P07LogY ^ 2)) = q11EdgeS000G008082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 3 q11EdgeS000G008082P07LogP3 q11EdgeS000G008082P07LogP4 q11EdgeS000G008082P07LogP3_exact hBridge19
theorem q11EdgeS000G008082P07LogP5_exact : (q11EdgeS000G008082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P07LogP5 := by
  have hBridge1 : q11EdgeS000G008082P07LogP5 = N3.frac (87372179091592471835421318253680190297621140900914350566427461412591329987685889545625875449562283436620193047449) (1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625) := rfl
  have hBridge2 : q11EdgeS000G008082P07LogP4 = N3.frac (2254750717709346234874741500003490336264877797035080072278191181727850915135121336332255841) (258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625) := rfl
  have hBridge3 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt4 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge8 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge10 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge9.trans hBridge8
  have hInt11 : (258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2254750717709346234874741500003490336264877797035080072278191181727850915135121336332255841 : Int) * (38750261128802701253689 : Int) * (1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625 : Int) = (87372179091592471835421318253680190297621140900914350566427461412591329987685889545625875449562283436620193047449 : Int) * 258233008311381932352597986893120138154765842893078512843920821421226746844825989646721833250390625 * 4008694301041926008839225 := rfl
  have hBridge15 : (q11EdgeS000G008082P07LogP4 * (q11EdgeS000G008082P07LogY ^ 2)) = N3.frac (87372179091592471835421318253680190297621140900914350566427461412591329987685889545625875449562283436620193047449) (1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87372179091592471835421318253680190297621140900914350566427461412591329987685889545625875449562283436620193047449 : Int) * 1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625 = (87372179091592471835421318253680190297621140900914350566427461412591329987685889545625875449562283436620193047449 : Int) * 1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625 := rfl
  have hBridge19 : (q11EdgeS000G008082P07LogP4 * (q11EdgeS000G008082P07LogY ^ 2)) = q11EdgeS000G008082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 4 q11EdgeS000G008082P07LogP4 q11EdgeS000G008082P07LogP5 q11EdgeS000G008082P07LogP4_exact hBridge19
theorem q11EdgeS000G008082P07LogP6_exact : (q11EdgeS000G008082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P07LogP6 := by
  have hBridge1 : q11EdgeS000G008082P07LogP6 = N3.frac (3385694755191723870675922632529867436073297396013676842247113303934140354721409975805295308334351945258503529747283432594592513763289361) (4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625) := rfl
  have hBridge2 : q11EdgeS000G008082P07LogP5 = N3.frac (87372179091592471835421318253680190297621140900914350566427461412591329987685889545625875449562283436620193047449) (1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625) := rfl
  have hBridge3 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hInt4 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge8 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge10 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge9.trans hBridge8
  have hInt11 : (1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87372179091592471835421318253680190297621140900914350566427461412591329987685889545625875449562283436620193047449 : Int) * (38750261128802701253689 : Int) * (4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625 : Int) = (3385694755191723870675922632529867436073297396013676842247113303934140354721409975805295308334351945258503529747283432594592513763289361 : Int) * 1035177188758749065045269734389513378127216386002561752693176016702576522557336051348757982104498672377228798856434072265625 * 4008694301041926008839225 := rfl
  have hBridge15 : (q11EdgeS000G008082P07LogP5 * (q11EdgeS000G008082P07LogY ^ 2)) = N3.frac (3385694755191723870675922632529867436073297396013676842247113303934140354721409975805295308334351945258503529747283432594592513763289361) (4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3385694755191723870675922632529867436073297396013676842247113303934140354721409975805295308334351945258503529747283432594592513763289361 : Int) * 4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625 = (3385694755191723870675922632529867436073297396013676842247113303934140354721409975805295308334351945258503529747283432594592513763289361 : Int) * 4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625 := rfl
  have hBridge19 : (q11EdgeS000G008082P07LogP5 * (q11EdgeS000G008082P07LogY ^ 2)) = q11EdgeS000G008082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07LogY ^ 2) 5 q11EdgeS000G008082P07LogP5 q11EdgeS000G008082P07LogP6 q11EdgeS000G008082P07LogP5_exact hBridge19
def q11EdgeS000G008082P07LogPositive : QI := ⟨((272608847745 : Rat) / 549755813888), ((136304423873 : Rat) / 274877906944)⟩
theorem q11EdgeS000G008082P07LogPositive_exact : logPos q11EdgeS000G008082P07LogArgument q11EdgeS000G008082P07LogK = q11EdgeS000G008082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G008082P07LogArgument q11EdgeS000G008082P07LogK q11EdgeS000G008082P07LogDown q11EdgeS000G008082P07LogUp q11EdgeS000G008082P07LogY q11EdgeS000G008082P07LogH0 q11EdgeS000G008082P07LogP6 q11EdgeS000G008082P07LogPositive
    q11EdgeS000G008082P07LogDown_exact q11EdgeS000G008082P07LogUp_exact q11EdgeS000G008082P07LogY_exact q11EdgeS000G008082P07LogH0_exact q11EdgeS000G008082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P07LogDown = N3.frac (902660767659) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P07LogUp = N3.frac (225665191915) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G008082P07LogY = N3.frac (-196850860117) (2002172395435) := rfl
  have hBridge7 : q11EdgeS000G008082P07LogH0 = N3.frac (719702815554771072595781913454177915223881146464515679398775279559357736685393874785970856653116547559936018618084476445667612) (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125) := rfl
  have hBridge8 : q11EdgeS000G008082P07LogP6 = N3.frac (3385694755191723870675922632529867436073297396013676842247113303934140354721409975805295308334351945258503529747283432594592513763289361) (4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902660767659 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902660767658 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G008082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2002172395435 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002172395434 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-196850860117 : Int) * 1 < (0 : Int) * 2002172395435 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196850860116 rfl
  have hBridge16 : q11EdgeS000G008082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G008082P07LogY) = N3.frac (196850860117) (2002172395435) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-196850860117) (2002172395435))
  have hInt18 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-196850860117 : Int) * (719702815554771072595781913454177915223881146464515679398775279559357736685393874785970856653116547559936018618084476445667612 : Int) * (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 : Int) = (-141674118270583292163510317529606977078966912300519965109481531217656699222618188882541762417061304295818942874458454919295296440489430604 : Int) * 2002172395435 * 717377791809813102076371925931932771042160955499775294616370979574885530132233883584689281598417579957419557607508812080078125 := rfl
  have hBridge22 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0) = N3.frac (-141674118270583292163510317529606977078966912300519965109481531217656699222618188882541762417061304295818942874458454919295296440489430604) (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-141674118270583292163510317529606977078966912300519965109481531217656699222618188882541762417061304295818942874458454919295296440489430604 : Int) * (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 : Int) = (-283348236541166584327020635059213954157933824601039930218963062435313398445236377765083524834122608591637885748916909838590592880978861208 : Int) * 1 * 1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) = N3.frac (-283348236541166584327020635059213954157933824601039930218963062435313398445236377765083524834122608591637885748916909838590592880978861208) (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8308432602956337397143345268406131675115699681735569868558138413915392888202377592544490373782409852471231271947693082833299543462030845267664531445369873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196850860117 : Int) * (3385694755191723870675922632529867436073297396013676842247113303934140354721409975805295308334351945258503529747283432594592513763289361 : Int) * (8308432602956337397143345268406131675115699681735569868558138413915392888202377592544490373782409852471231271947693082833299543462030845267664531445369873046875 : Int) = (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237 : Int) * 2002172395435 * 4149708897145799488902114490862167676420619485412793533397793763352407324117601974306180320181280600061601693854587554637898180188697056172119140625 := rfl
  have hBridge32 : ((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) = N3.frac (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237) (8308432602956337397143345268406131675115699681735569868558138413915392888202377592544490373782409852471231271947693082833299543462030845267664531445369873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2002172395435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-196850860117 : Int) * (-196850860117 : Int) * (4008694301041926008839225 : Int) = (38750261128802701253689 : Int) * 2002172395435 * 2002172395435 := rfl
  have hBridge37 : (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) = N3.frac (38750261128802701253689) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G008082P07LogY ^ 2) = (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogY) := pow_two q11EdgeS000G008082P07LogY
  have hBridge39 : (q11EdgeS000G008082P07LogY ^ 2) = N3.frac (38750261128802701253689) (4008694301041926008839225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4008694301041926008839225 - (38750261128802701253689 : Int) * 1) * (4008694301041926008839225 : Int) = (3969944039913123307585536 : Int) * 1 * 4008694301041926008839225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2)) = N3.frac (3969944039913123307585536) (4008694301041926008839225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8308432602956337397143345268406131675115699681735569868558138413915392888202377592544490373782409852471231271947693082833299543462030845267664531445369873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4008694301041926008839225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8228118688060922485762567930845653738238226057987035130966007863142637402251020334400254591524017173564889045326417319058228112551505384521640548761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3969944039913123307585536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237 : Int) * 4008694301041926008839225 * (8228118688060922485762567930845653738238226057987035130966007863142637402251020334400254591524017173564889045326417319058228112551505384521640548761600000000000 : Int) = (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237 : Int) * 8308432602956337397143345268406131675115699681735569868558138413915392888202377592544490373782409852471231271947693082833299543462030845267664531445369873046875 * (3969944039913123307585536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))) = N3.frac (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237) (8228118688060922485762567930845653738238226057987035130966007863142637402251020334400254591524017173564889045326417319058228112551505384521640548761600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8228118688060922485762567930845653738238226057987035130966007863142637402251020334400254591524017173564889045326417319058228112551505384521640548761600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237 : Int) * (4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000 : Int) = (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237 : Int) * 1 * 8228118688060922485762567930845653738238226057987035130966007863142637402251020334400254591524017173564889045326417319058228112551505384521640548761600000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2)))) = N3.frac (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237) (4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G008082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G008082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G008082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G008082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((225665191915 : Int) * 1099511627776 - (902660767659 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G008082P07LogUp - q11EdgeS000G008082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902660767659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902660767659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902660767659 : Int) = (1 : Int) * 1099511627776 * (902660767659 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G008082P07LogUp - q11EdgeS000G008082P07LogDown) / q11EdgeS000G008082P07LogDown) = N3.frac (1) (902660767659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3016976852289004911446274907976739704020682887928579548020869549818967047492040789280093350225472963640459316619686350321350307935551974324601534545920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-283348236541166584327020635059213954157933824601039930218963062435313398445236377765083524834122608591637885748916909838590592880978861208 : Int) * 4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000 - (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237 : Int) * 1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375) * (3016976852289004911446274907976739704020682887928579548020869549818967047492040789280093350225472963640459316619686350321350307935551974324601534545920000000000 : Int) = (-595172826919270833609319824695341685268904656023237208114601940969407673757570462083691348893826352570565914711896118716520602057656112302821818693574123121273 : Int) * 1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 * 4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) = N3.frac (-595172826919270833609319824695341685268904656023237208114601940969407673757570462083691348893826352570565914711896118716520602057656112302821818693574123121273) (3016976852289004911446274907976739704020682887928579548020869549818967047492040789280093350225472963640459316619686350321350307935551974324601534545920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G008082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3016976852289004911446274907976739704020682887928579548020869549818967047492040789280093350225472963640459316619686350321350307935551974324601534545920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (147313322865674067941712641991051743360384906637137673243206520987254250365822304164067058116478172052756802569320622574284683004665623746318434304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-595172826919270833609319824695341685268904656023237208114601940969407673757570462083691348893826352570565914711896118716520602057656112302821818693574123121273 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3016976852289004911446274907976739704020682887928579548020869549818967047492040789280093350225472963640459316619686350321350307935551974324601534545920000000000) * (147313322865674067941712641991051743360384906637137673243206520987254250365822304164067058116478172052756802569320622574284683004665623746318434304000000000000000000000 : Int) = (73048641213841381973862739703140236058893801973898634064967967668423957801330013827833852565915008008481816398857011244034477618368325976656690447191267150433358837643 : Int) * 3016976852289004911446274907976739704020682887928579548020869549818967047492040789280093350225472963640459316619686350321350307935551974324601534545920000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) + ((q11EdgeS000G008082P07LogK : Rat) * L2.lo)) = N3.frac (73048641213841381973862739703140236058893801973898634064967967668423957801330013827833852565915008008481816398857011244034477618368325976656690447191267150433358837643) (147313322865674067941712641991051743360384906637137673243206520987254250365822304164067058116478172052756802569320622574284683004665623746318434304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6464950397762153381670589088521585080044320474132670460044720463897786530340087405600200036197442064943841392756470750688607802719039944981289002598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-283348236541166584327020635059213954157933824601039930218963062435313398445236377765083524834122608591637885748916909838590592880978861208 : Int) * 4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000 + (666476924653106595182515844376051328483018105461628653492028776939789168747909035652256541168801899041928519739033239350429729297432671252005315237 : Int) * 1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375) * (6464950397762153381670589088521585080044320474132670460044720463897786530340087405600200036197442064943841392756470750688607802719039944981289002598400000000000 : Int) = (-1275370343396342858828204146476587132922470958731704531914124754880612924752983081363273747803292234950396439842788479044792899942733175785397680233723961411983 : Int) * 1436314011859724222523897751257122230956860801651813539226292343542066019830774587004430263628072991768762360956343895825241284573193359375 * 4114059344030461242881283965422826869119113028993517565483003931571318701125510167200127295762008586782444522663208659529114056275752692260820274380800000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) = N3.frac (-1275370343396342858828204146476587132922470958731704531914124754880612924752983081363273747803292234950396439842788479044792899942733175785397680233723961411983) (6464950397762153381670589088521585080044320474132670460044720463897786530340087405600200036197442064943841392756470750688607802719039944981289002598400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6464950397762153381670589088521585080044320474132670460044720463897786530340087405600200036197442064943841392756470750688607802719039944981289002598400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902660767659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45254652784335073671694123619651095560310243318928693220313043247284505712380611839201400253382094454606889749295295254820254619033279614869023018188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1275370343396342858828204146476587132922470958731704531914124754880612924752983081363273747803292234950396439842788479044792899942733175785397680233723961411983 : Int) * 902660767659 + (1 : Int) * 6464950397762153381670589088521585080044320474132670460044720463897786530340087405600200036197442064943841392756470750688607802719039944981289002598400000000000) * (45254652784335073671694123619651095560310243318928693220313043247284505712380611839201400253382094454606889749295295254820254619033279614869023018188800000000000 : Int) = (-8927592403724265282998147680927166855551109269392637290444611894510413129706907512051037108838405160370705893419207792904533456901594058573052680112867729883881 : Int) * 6464950397762153381670589088521585080044320474132670460044720463897786530340087405600200036197442064943841392756470750688607802719039944981289002598400000000000 * 902660767659 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) + ((q11EdgeS000G008082P07LogUp - q11EdgeS000G008082P07LogDown) / q11EdgeS000G008082P07LogDown)) = N3.frac (-8927592403724265282998147680927166855551109269392637290444611894510413129706907512051037108838405160370705893419207792904533456901594058573052680112867729883881) (45254652784335073671694123619651095560310243318928693220313043247284505712380611839201400253382094454606889749295295254820254619033279614869023018188800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G008082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45254652784335073671694123619651095560310243318928693220313043247284505712380611839201400253382094454606889749295295254820254619033279614869023018188800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (441939968597022203825137925973155230081154719911413019729619562961762751097466912492201174349434516158270407707961867722854049013996871238955302912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8927592403724265282998147680927166855551109269392637290444611894510413129706907512051037108838405160370705893419207792904533456901594058573052680112867729883881 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45254652784335073671694123619651095560310243318928693220313043247284505712380611839201400253382094454606889749295295254820254619033279614869023018188800000000000) * (441939968597022203825137925973155230081154719911413019729619562961762751097466912492201174349434516158270407707961867722854049013996871238955302912000000000000000000000 : Int) = (219145923642156931284741581827070058734827447860910471792899288389545610414507253030880636118461535158521467043373925160793691289797779895049122659052096339484481034591 : Int) * 45254652784335073671694123619651095560310243318928693220313043247284505712380611839201400253382094454606889749295295254820254619033279614869023018188800000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) + ((q11EdgeS000G008082P07LogUp - q11EdgeS000G008082P07LogDown) / q11EdgeS000G008082P07LogDown)) + ((q11EdgeS000G008082P07LogK : Rat) * L2.hi)) = N3.frac (219145923642156931284741581827070058734827447860910471792899288389545610414507253030880636118461535158521467043373925160793691289797779895049122659052096339484481034591) (441939968597022203825137925973155230081154719911413019729619562961762751097466912492201174349434516158270407707961867722854049013996871238955302912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (147313322865674067941712641991051743360384906637137673243206520987254250365822304164067058116478172052756802569320622574284683004665623746318434304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545217695490 : Int) * 147313322865674067941712641991051743360384906637137673243206520987254250365822304164067058116478172052756802569320622574284683004665623746318434304000000000000000000000 ≤ (73048641213841381973862739703140236058893801973898634064967967668423957801330013827833852565915008008481816398857011244034477618368325976656690447191267150433358837643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58600247316950507234067251619247854159681150074200197596283231455571386431715558736275828782131364938542083915117052629037514722825568980377422825059439387970233171968 rfl
  have hInt115 : (73048641213841381973862739703140236058893801973898634064967967668423957801330013827833852565915008008481816398857011244034477618368325976656690447191267150433358837643 : Int) * 1099511627776 < ((545217695490 : Int)+1) * 147313322865674067941712641991051743360384906637137673243206520987254250365822304164067058116478172052756802569320622574284683004665623746318434304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88713075548723560707645390371803889200703756562937475646923289531682863934106745427791229334346807114214718654203569945247168281840054765941011478940560612029766828031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) + ((q11EdgeS000G008082P07LogK : Rat) * L2.lo))) = N3.frac (545217695490) 1099511627776 := root129_rdn_cert (545217695490 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (441939968597022203825137925973155230081154719911413019729619562961762751097466912492201174349434516158270407707961867722854049013996871238955302912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545217695492 : Int)-1) * 441939968597022203825137925973155230081154719911413019729619562961762751097466912492201174349434516158270407707961867722854049013996871238955302912000000000000000000000 < (219145923642156931284741581827070058734827447860910471792899288389545610414507253030880636118461535158521467043373925160793691289797779895049122659052096339484481034591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 429615638027410451887852345460997041715263795938335703458485983405266708320994024605392828164998115343629596220013569407454974288959058300574337619752843033750972399615 rfl
  have hInt119 : (219145923642156931284741581827070058734827447860910471792899288389545610414507253030880636118461535158521467043373925160793691289797779895049122659052096339484481034591 : Int) * 1099511627776 ≤ (545217695492 : Int) * 441939968597022203825137925973155230081154719911413019729619562961762751097466912492201174349434516158270407707961867722854049013996871238955302912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12324330569611751937285580512158188365890923973077316271133579556496042776472887886808346184436400814640811487948298315399074725037812938380965292247156966249027600384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) + ((q11EdgeS000G008082P07LogUp - q11EdgeS000G008082P07LogDown) / q11EdgeS000G008082P07LogDown)) + ((q11EdgeS000G008082P07LogK : Rat) * L2.hi))) = N3.frac (545217695492) 1099511627776 := root129_rup_cert (545217695492 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G008082P07LogPositive.lo = N3.frac (272608847745) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G008082P07LogPositive.hi = N3.frac (136304423873) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545217695490 : Int) * 549755813888 = (272608847745 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) + ((q11EdgeS000G008082P07LogK : Rat) * L2.lo))) = q11EdgeS000G008082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545217695492 : Int) * 274877906944 = (136304423873 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G008082P07LogY * q11EdgeS000G008082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G008082P07LogY) * q11EdgeS000G008082P07LogP6) / ((1 : Rat) - (q11EdgeS000G008082P07LogY ^ 2))))) + ((q11EdgeS000G008082P07LogUp - q11EdgeS000G008082P07LogDown) / q11EdgeS000G008082P07LogDown)) + ((q11EdgeS000G008082P07LogK : Rat) * L2.hi))) = q11EdgeS000G008082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G008082P07LogValue : QI := ⟨((272608847745 : Rat) / 549755813888), ((136304423873 : Rat) / 274877906944)⟩
theorem q11EdgeS000G008082P07LogValue_exact : logI q11EdgeS000G008082P07LogArgument = q11EdgeS000G008082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G008082P07LogArgument q11EdgeS000G008082P07LogK q11EdgeS000G008082P07LogPositive q11EdgeS000G008082P07LogValue q11EdgeS000G008082P07LogK_exact q11EdgeS000G008082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P07LogArgument = N3.frac (641433574855399498931132060411569435556969) (390658206974199324576280729988801812890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390658206974199324576280729988801812890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390658206974199324576280729988801812890624 rfl
  have hInt7 : (0 : Int) * 390658206974199324576280729988801812890625 < (641433574855399498931132060411569435556969 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641433574855399498931132060411569435556968 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G008082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P07LogPositive.lo = N3.frac (272608847745) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G008082P07LogPositive.hi = N3.frac (136304423873) (274877906944) := rfl
  have hBridge11 : q11EdgeS000G008082P07LogValue.lo = N3.frac (272608847745) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G008082P07LogValue.hi = N3.frac (136304423873) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272608847745 : Int) * 549755813888 = (272608847745 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G008082P07LogPositive.lo = q11EdgeS000G008082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (136304423873 : Int) * 274877906944 = (136304423873 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS000G008082P07LogPositive.hi = q11EdgeS000G008082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G008082P07AtanMagnitude : Rat := ((800841124293127740563 : Rat) / 9331050118750000000)
def q11EdgeS000G008082P07AtanReduced : Rat := ((9331050118750000000 : Rat) / 800841124293127740563)
def q11EdgeS000G008082P07AtanRatio : Rat := ((9331050118750000000 : Rat) / 800841124293127740563)
def q11EdgeS000G008082P07AtanDown : Rat := ((12811028047 : Rat) / 1099511627776)
def q11EdgeS000G008082P07AtanUp : Rat := ((800689253 : Rat) / 68719476736)
def q11EdgeS000G008082P07AtanIndex : Nat := 0
theorem q11EdgeS000G008082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G008082P07AtanArgument = q11EdgeS000G008082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G008082P07AtanArgument = N3.frac (800841124293127740563) (9331050118750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9331050118750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9331050118749999999 rfl
  have hInt5 : (0 : Int) * 9331050118750000000 ≤ (800841124293127740563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800841124293127740563 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G008082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G008082P07AtanMagnitude = N3.frac (800841124293127740563) (9331050118750000000) := rfl
  have hInt8 : (9331050118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9331050118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800841124293127740563 : Int) * 9331050118750000000 = (800841124293127740563 : Int) * 9331050118750000000 := rfl
  have hBridge11 : q11EdgeS000G008082P07AtanArgument = q11EdgeS000G008082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G008082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G008082P07AtanMagnitude = q11EdgeS000G008082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G008082P07AtanMagnitude = N3.frac (800841124293127740563) (9331050118750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (9331050118750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9331050118749999999 rfl
  have hInt5 : (1 : Int) * 9331050118750000000 < (800841124293127740563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791510074174377740562 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (9331050118750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 9331050118750000000 * (800841124293127740563 : Int) = (9331050118750000000 : Int) * 1 * (800841124293127740563 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G008082P07AtanMagnitude) = N3.frac (9331050118750000000) (800841124293127740563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G008082P07AtanReduced = N3.frac (9331050118750000000) (800841124293127740563) := rfl
  have hInt14 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9331050118750000000 : Int) * 800841124293127740563 = (9331050118750000000 : Int) * 800841124293127740563 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G008082P07AtanMagnitude) = q11EdgeS000G008082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G008082P07AtanIndex_exact : atIdx q11EdgeS000G008082P07AtanReduced = q11EdgeS000G008082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G008082P07AtanReduced = N3.frac (9331050118750000000) (800841124293127740563) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800841124293127740563 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800841124293127740562 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (9331050118750000000 : Int) * 8 < (1 : Int) * 800841124293127740563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 726192723343127740562 rfl
  have hBridge13 : q11EdgeS000G008082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G008082P07AtanIndex]
theorem q11EdgeS000G008082P07AtanRatio_exact : (q11EdgeS000G008082P07AtanReduced - (q11EdgeS000G008082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G008082P07AtanReduced * ((q11EdgeS000G008082P07AtanIndex : Rat) / 4)) = q11EdgeS000G008082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G008082P07AtanReduced = N3.frac (9331050118750000000) (800841124293127740563) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G008082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G008082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G008082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G008082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((9331050118750000000 : Int) * 1 - (0 : Int) * 800841124293127740563) * (800841124293127740563 : Int) = (9331050118750000000 : Int) * 800841124293127740563 * 1 := rfl
  have hBridge16 : (q11EdgeS000G008082P07AtanReduced - ((q11EdgeS000G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (9331050118750000000) (800841124293127740563) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9331050118750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800841124293127740563 * 1 := rfl
  have hBridge22 : (q11EdgeS000G008082P07AtanReduced * ((q11EdgeS000G008082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G008082P07AtanReduced * ((q11EdgeS000G008082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (9331050118750000000 : Int) * 1 * (800841124293127740563 : Int) = (9331050118750000000 : Int) * 800841124293127740563 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P07AtanReduced - ((q11EdgeS000G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P07AtanReduced * ((q11EdgeS000G008082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (9331050118750000000) (800841124293127740563) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G008082P07AtanRatio = N3.frac (9331050118750000000) (800841124293127740563) := rfl
  have hInt35 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800841124293127740563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (9331050118750000000 : Int) * 800841124293127740563 = (9331050118750000000 : Int) * 800841124293127740563 := rfl
  have hBridge38 : ((q11EdgeS000G008082P07AtanReduced - ((q11EdgeS000G008082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G008082P07AtanReduced * ((q11EdgeS000G008082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G008082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G008082P07AtanDown_exact : rdn q11EdgeS000G008082P07AtanRatio = q11EdgeS000G008082P07AtanDown := by
  have hBridge1 : q11EdgeS000G008082P07AtanRatio = N3.frac (9331050118750000000) (800841124293127740563) := rfl
  have hInt2 : 0 < (800841124293127740563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (12811028047 : Int) * 800841124293127740563 ≤ (9331050118750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415978064693667429539 rfl
  have hInt4 : (9331050118750000000 : Int) * 1099511627776 < ((12811028047 : Int)+1) * 800841124293127740563 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384863059599460311023 rfl
  have hBridge5 : (rdn q11EdgeS000G008082P07AtanRatio) = N3.frac (12811028047) 1099511627776 := root129_rdn_cert (12811028047 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12811028047 : Int) * 1099511627776 = (12811028047 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G008082P07AtanRatio) = q11EdgeS000G008082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G008082P07AtanUp_exact : rup q11EdgeS000G008082P07AtanRatio = q11EdgeS000G008082P07AtanUp := by
  have hBridge1 : q11EdgeS000G008082P07AtanRatio = N3.frac (9331050118750000000) (800841124293127740563) := rfl
  have hInt2 : 0 < (800841124293127740563 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((12811028048 : Int)-1) * 800841124293127740563 < (9331050118750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415978064693667429538 rfl
  have hInt4 : (9331050118750000000 : Int) * 1099511627776 ≤ (12811028048 : Int) * 800841124293127740563 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384863059599460311024 rfl
  have hBridge5 : (rup q11EdgeS000G008082P07AtanRatio) = N3.frac (12811028048) 1099511627776 := root129_rup_cert (12811028048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G008082P07AtanUp = N3.frac (800689253) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12811028048 : Int) * 68719476736 = (800689253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G008082P07AtanRatio) = q11EdgeS000G008082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G008082P07AtanH0 : Rat := ((8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G008082P07AtanH1 : Rat := ((2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G008082P07AtanH2 : Rat := ((1224306295146061992252781063843294055250891255259323957951221285013016128613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G008082P07AtanH3 : Rat := ((144673386079916054088788273747230883841480241804159 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G008082P07AtanH4 : Rat := ((13296706913804331736060055 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G008082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G008082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G008082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G008082P07AtanP1 : Rat := ((164122439621020634209 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G008082P07AtanP2 : Rat := ((26936175187155563697082459615348581055681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G008082P07AtanP3 : Rat := ((4420830785775173184277107894095056791340966523766257362391329 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G008082P07AtanP4 : Rat := ((725557533713135066963725266031613990029626081188309234369731006398009680422373761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G008082P07AtanP5 : Rat := ((119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G008082P07AtanP6 : Rat := ((19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G008082P07AtanH6_exact : hsum (-q11EdgeS000G008082P07AtanDown ^ 2) 6 0 = q11EdgeS000G008082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge8 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (-164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G008082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G008082P07AtanH5_exact : hsum (-q11EdgeS000G008082P07AtanDown ^ 2) 5 1 = q11EdgeS000G008082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge8 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (-164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-164122439621020634209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH6)) = q11EdgeS000G008082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P07AtanDown ^ 2) 5 0 q11EdgeS000G008082P07AtanH6 q11EdgeS000G008082P07AtanH5 q11EdgeS000G008082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_83cf2dff46e1cdde : q11EdgeS000G008082P07AtanH4 = N3.frac (13296706913804331736060055) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanH4_exact : hsum (-q11EdgeS000G008082P07AtanDown ^ 2) 4 2 = q11EdgeS000G008082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge8 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (-164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P07AtanH4 = N3.frac (13296706913804331736060055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83cf2dff46e1cdde
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-164122439621020634209 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-164122439621020634209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH5) = N3.frac (-164122439621020634209) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-164122439621020634209 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296706913804331736060055 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH5)) = N3.frac (13296706913804331736060055) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296706913804331736060055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296706913804331736060055 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH5)) = q11EdgeS000G008082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P07AtanDown ^ 2) 4 1 q11EdgeS000G008082P07AtanH5 q11EdgeS000G008082P07AtanH4 q11EdgeS000G008082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d73d7cfbe3f691b6 : q11EdgeS000G008082P07AtanH3 = N3.frac (144673386079916054088788273747230883841480241804159) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanH3_exact : hsum (-q11EdgeS000G008082P07AtanDown ^ 2) 3 3 = q11EdgeS000G008082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge8 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (-164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P07AtanH3 = N3.frac (144673386079916054088788273747230883841480241804159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d73d7cfbe3f691b6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P07AtanH4 = N3.frac (13296706913804331736060055) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_83cf2dff46e1cdde
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-164122439621020634209 : Int) * (13296706913804331736060055 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2182287977619259053789241668733586351011421495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH4) = N3.frac (-2182287977619259053789241668733586351011421495) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2182287977619259053789241668733586351011421495 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144673386079916054088788273747230883841480241804159 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH4)) = N3.frac (144673386079916054088788273747230883841480241804159) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144673386079916054088788273747230883841480241804159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144673386079916054088788273747230883841480241804159 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH4)) = q11EdgeS000G008082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P07AtanDown ^ 2) 3 2 q11EdgeS000G008082P07AtanH4 q11EdgeS000G008082P07AtanH3 q11EdgeS000G008082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d5fffe78e8d2ba5d : q11EdgeS000G008082P07AtanH2 = N3.frac (1224306295146061992252781063843294055250891255259323957951221285013016128613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanH2_exact : hsum (-q11EdgeS000G008082P07AtanDown ^ 2) 2 4 = q11EdgeS000G008082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge8 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (-164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P07AtanH2 = N3.frac (1224306295146061992252781063843294055250891255259323957951221285013016128613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5fffe78e8d2ba5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P07AtanH3 = N3.frac (144673386079916054088788273747230883841480241804159) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d73d7cfbe3f691b6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-164122439621020634209 : Int) * (144673386079916054088788273747230883841480241804159 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-23744149071669629688820834309695243511017055095996005410362496553875231 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH3) = N3.frac (-23744149071669629688820834309695243511017055095996005410362496553875231) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-23744149071669629688820834309695243511017055095996005410362496553875231 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224306295146061992252781063843294055250891255259323957951221285013016128613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH3)) = N3.frac (1224306295146061992252781063843294055250891255259323957951221285013016128613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224306295146061992252781063843294055250891255259323957951221285013016128613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224306295146061992252781063843294055250891255259323957951221285013016128613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH3)) = q11EdgeS000G008082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P07AtanDown ^ 2) 2 3 q11EdgeS000G008082P07AtanH3 q11EdgeS000G008082P07AtanH2 q11EdgeS000G008082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8914be10329838ba : q11EdgeS000G008082P07AtanH1 = N3.frac (2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanH1_exact : hsum (-q11EdgeS000G008082P07AtanDown ^ 2) 1 5 = q11EdgeS000G008082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge8 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (-164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P07AtanH1 = N3.frac (2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8914be10329838ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P07AtanH2 = N3.frac (1224306295146061992252781063843294055250891255259323957951221285013016128613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d5fffe78e8d2ba5d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-164122439621020634209 : Int) * (1224306295146061992252781063843294055250891255259323957951221285013016128613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-200936136002745027291404089448628275053965222920519799423725351452505844479186470118191171522117 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH2) = N3.frac (-200936136002745027291404089448628275053965222920519799423725351452505844479186470118191171522117) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-200936136002745027291404089448628275053965222920519799423725351452505844479186470118191171522117 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH2)) = N3.frac (2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH2)) = q11EdgeS000G008082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P07AtanDown ^ 2) 1 4 q11EdgeS000G008082P07AtanH2 q11EdgeS000G008082P07AtanH1 q11EdgeS000G008082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fa6bf24d41d2e9ac : q11EdgeS000G008082P07AtanH0 = N3.frac (8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanH0_exact : hsum (-q11EdgeS000G008082P07AtanDown ^ 2) 0 6 = q11EdgeS000G008082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge8 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (-164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G008082P07AtanH0 = N3.frac (8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa6bf24d41d2e9ac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G008082P07AtanH1 = N3.frac (2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8914be10329838ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-164122439621020634209 : Int) * (2466864090352648400138958666536384064091069758099013429489409331683211277432160648806403019240223163 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-404867752722166527438463423189224349660620863673787131849465918383929696415182567710590757429594674284470375008951983067 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH1) = N3.frac (-404867752722166527438463423189224349660620863673787131849465918383929696415182567710590757429594674284470375008951983067) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-404867752722166527438463423189224349660620863673787131849465918383929696415182567710590757429594674284470375008951983067 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH1)) = N3.frac (8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G008082P07AtanDown ^ 2)) * q11EdgeS000G008082P07AtanH1)) = q11EdgeS000G008082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G008082P07AtanDown ^ 2) 0 5 q11EdgeS000G008082P07AtanH1 q11EdgeS000G008082P07AtanH0 q11EdgeS000G008082P07AtanH1_exact hBridge33
theorem q11EdgeS000G008082P07AtanP0_exact : (q11EdgeS000G008082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G008082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G008082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9bbb6813a3067e1e : q11EdgeS000G008082P07AtanP1 = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanP1_exact : (q11EdgeS000G008082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G008082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G008082P07AtanP1 = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bbb6813a3067e1e
  have hBridge2 : q11EdgeS000G008082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge10 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (164122439621020634209 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P07AtanP0 * (q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (164122439621020634209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (164122439621020634209 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P07AtanP0 * (q11EdgeS000G008082P07AtanDown ^ 2)) = q11EdgeS000G008082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07AtanDown ^ 2) 0 q11EdgeS000G008082P07AtanP0 q11EdgeS000G008082P07AtanP1 q11EdgeS000G008082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fd632d1d3dd0e766 : q11EdgeS000G008082P07AtanP2 = N3.frac (26936175187155563697082459615348581055681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanP2_exact : (q11EdgeS000G008082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G008082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G008082P07AtanP2 = N3.frac (26936175187155563697082459615348581055681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd632d1d3dd0e766
  have hBridge2 : q11EdgeS000G008082P07AtanP1 = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bbb6813a3067e1e
  have hBridge3 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge10 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (164122439621020634209 : Int) * (164122439621020634209 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26936175187155563697082459615348581055681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P07AtanP1 * (q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (26936175187155563697082459615348581055681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26936175187155563697082459615348581055681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26936175187155563697082459615348581055681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P07AtanP1 * (q11EdgeS000G008082P07AtanDown ^ 2)) = q11EdgeS000G008082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07AtanDown ^ 2) 1 q11EdgeS000G008082P07AtanP1 q11EdgeS000G008082P07AtanP2 q11EdgeS000G008082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68a4c460187046e1 : q11EdgeS000G008082P07AtanP3 = N3.frac (4420830785775173184277107894095056791340966523766257362391329) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanP3_exact : (q11EdgeS000G008082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G008082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G008082P07AtanP3 = N3.frac (4420830785775173184277107894095056791340966523766257362391329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68a4c460187046e1
  have hBridge2 : q11EdgeS000G008082P07AtanP2 = N3.frac (26936175187155563697082459615348581055681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fd632d1d3dd0e766
  have hBridge3 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge10 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26936175187155563697082459615348581055681 : Int) * (164122439621020634209 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4420830785775173184277107894095056791340966523766257362391329 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P07AtanP2 * (q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (4420830785775173184277107894095056791340966523766257362391329) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4420830785775173184277107894095056791340966523766257362391329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4420830785775173184277107894095056791340966523766257362391329 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P07AtanP2 * (q11EdgeS000G008082P07AtanDown ^ 2)) = q11EdgeS000G008082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07AtanDown ^ 2) 2 q11EdgeS000G008082P07AtanP2 q11EdgeS000G008082P07AtanP3 q11EdgeS000G008082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4d59001b210040cc : q11EdgeS000G008082P07AtanP4 = N3.frac (725557533713135066963725266031613990029626081188309234369731006398009680422373761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanP4_exact : (q11EdgeS000G008082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G008082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G008082P07AtanP4 = N3.frac (725557533713135066963725266031613990029626081188309234369731006398009680422373761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d59001b210040cc
  have hBridge2 : q11EdgeS000G008082P07AtanP3 = N3.frac (4420830785775173184277107894095056791340966523766257362391329) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_68a4c460187046e1
  have hBridge3 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge10 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4420830785775173184277107894095056791340966523766257362391329 : Int) * (164122439621020634209 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (725557533713135066963725266031613990029626081188309234369731006398009680422373761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P07AtanP3 * (q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (725557533713135066963725266031613990029626081188309234369731006398009680422373761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (725557533713135066963725266031613990029626081188309234369731006398009680422373761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (725557533713135066963725266031613990029626081188309234369731006398009680422373761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P07AtanP3 * (q11EdgeS000G008082P07AtanDown ^ 2)) = q11EdgeS000G008082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07AtanDown ^ 2) 3 q11EdgeS000G008082P07AtanP3 q11EdgeS000G008082P07AtanP4 q11EdgeS000G008082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_24c140c8b67674d9 : q11EdgeS000G008082P07AtanP5 = N3.frac (119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanP5_exact : (q11EdgeS000G008082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G008082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G008082P07AtanP5 = N3.frac (119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24c140c8b67674d9
  have hBridge2 : q11EdgeS000G008082P07AtanP4 = N3.frac (725557533713135066963725266031613990029626081188309234369731006398009680422373761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4d59001b210040cc
  have hBridge3 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge10 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (725557533713135066963725266031613990029626081188309234369731006398009680422373761 : Int) * (164122439621020634209 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P07AtanP4 * (q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P07AtanP4 * (q11EdgeS000G008082P07AtanDown ^ 2)) = q11EdgeS000G008082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07AtanDown ^ 2) 4 q11EdgeS000G008082P07AtanP4 q11EdgeS000G008082P07AtanP5 q11EdgeS000G008082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_73ae30fbc3d33d41 : q11EdgeS000G008082P07AtanP6 = N3.frac (19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanP6_exact : (q11EdgeS000G008082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G008082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G008082P07AtanP6 = N3.frac (19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73ae30fbc3d33d41
  have hBridge2 : q11EdgeS000G008082P07AtanP5 = N3.frac (119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24c140c8b67674d9
  have hBridge3 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (12811028047 : Int) * (12811028047 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (164122439621020634209 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G008082P07AtanDown ^ 2) = (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanDown) := pow_two q11EdgeS000G008082P07AtanDown
  have hBridge10 : (q11EdgeS000G008082P07AtanDown ^ 2) = N3.frac (164122439621020634209) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (119080272518410653268163953146522687858374079434712721469674005628667523482554340236147043049460590049 : Int) * (164122439621020634209 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G008082P07AtanP5 * (q11EdgeS000G008082P07AtanDown ^ 2)) = N3.frac (19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G008082P07AtanP5 * (q11EdgeS000G008082P07AtanDown ^ 2)) = q11EdgeS000G008082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G008082P07AtanDown ^ 2) 5 q11EdgeS000G008082P07AtanP5 q11EdgeS000G008082P07AtanP6 q11EdgeS000G008082P07AtanP5_exact hBridge19
def q11EdgeS000G008082P07AtanSeries : QI := ⟨((1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Rat) / (45045 * 2 ^ 520)), ((1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G008082P07AtanShifted : QI := ⟨((1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Rat) / (45045 * 2 ^ 520)), ((1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G008082P07AtanPositive : QI := ⟨((4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G008082P07AtanValue : QI := ⟨((428574594455 : Rat) / 274877906944), ((857149188911 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_222610b151192631 : q11EdgeS000G008082P07AtanSeries.lo = N3.frac (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_01c379569497e9d2 : q11EdgeS000G008082P07AtanSeries.hi = N3.frac (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanSeries_exact : atser q11EdgeS000G008082P07AtanRatio = q11EdgeS000G008082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G008082P07AtanRatio q11EdgeS000G008082P07AtanDown q11EdgeS000G008082P07AtanUp q11EdgeS000G008082P07AtanH0 q11EdgeS000G008082P07AtanP6 q11EdgeS000G008082P07AtanSeries
    q11EdgeS000G008082P07AtanDown_exact q11EdgeS000G008082P07AtanUp_exact q11EdgeS000G008082P07AtanH0_exact q11EdgeS000G008082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P07AtanDown = N3.frac (12811028047) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G008082P07AtanUp = N3.frac (800689253) (68719476736) := rfl
  have hBridge6 : q11EdgeS000G008082P07AtanH0 = N3.frac (8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_fa6bf24d41d2e9ac
  have hBridge7 : q11EdgeS000G008082P07AtanP6 = N3.frac (19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_73ae30fbc3d33d41
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (12811028047 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12811028047 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G008082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (12811028047 : Int) * (8947090959818416096630321467567246920202769951289585684826385204494960080591939556824010558358247991251120020510561112564773 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (114621433225293878641047310511630201153292056773059706027320523180410764062608718024601149506151645289699509202924013672774831007188331 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanH0) = N3.frac (114621433225293878641047310511630201153292056773059706027320523180410764062608718024601149506151645289699509202924013672774831007188331) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (12811028047 : Int) * (19543744836457535179118326563586204632198121208019607894042400835493963810043133454329585388673073174377050498581334386241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (250375463243268911304174050337807996445371450056644718056519801310729403469665562963180311996172136550627715690460808532818981901327 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanP6) = N3.frac (250375463243268911304174050337807996445371450056644718056519801310729403469665562963180311996172136550627715690460808532818981901327) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (250375463243268911304174050337807996445371450056644718056519801310729403469665562963180311996172136550627715690460808532818981901327 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (250375463243268911304174050337807996445371450056644718056519801310729403469665562963180311996172136550627715690460808532818981901327 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanP6) / (13 : Rat)) = N3.frac (250375463243268911304174050337807996445371450056644718056519801310729403469665562963180311996172136550627715690460808532818981901327) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((114621433225293878641047310511630201153292056773059706027320523180410764062608718024601149506151645289699509202924013672774831007188331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (250375463243268911304174050337807996445371450056644718056519801310729403469665562963180311996172136550627715690460808532818981901327 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanH0) - ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanP6) / (13 : Rat))) = N3.frac (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((114621433225293878641047310511630201153292056773059706027320523180410764062608718024601149506151645289699509202924013672774831007188331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (250375463243268911304174050337807996445371450056644718056519801310729403469665562963180311996172136550627715690460808532818981901327 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1801394531394794578563311007919445840306461319800553820831999314086451418653659860890192451048610498933836851189806298328164317189910387026338206299682958917383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanH0) + ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanP6) / (13 : Rat))) = N3.frac (1801394531394794578563311007919445840306461319800553820831999314086451418653659860890192451048610498933836851189806298328164317189910387026338206299682958917383) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((800689253 : Int) * 1099511627776 - (12811028047 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G008082P07AtanUp - q11EdgeS000G008082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1801394531394794578563311007919445840306461319800553820831999314086451418653659860890192451048610498933836851189806298328164317189910387026338206299682958917383 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanH0) + ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P07AtanUp - q11EdgeS000G008082P07AtanDown)) = N3.frac (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G008082P07AtanSeries.lo = N3.frac (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_222610b151192631
  have hBridge52 : q11EdgeS000G008082P07AtanSeries.hi = N3.frac (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01c379569497e9d2
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanH0) - ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanP6) / (13 : Rat))) = q11EdgeS000G008082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanH0) + ((q11EdgeS000G008082P07AtanDown * q11EdgeS000G008082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G008082P07AtanUp - q11EdgeS000G008082P07AtanDown)) = q11EdgeS000G008082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3668dc5f80ea1a7c : q11EdgeS000G008082P07AtanShifted.lo = N3.frac (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af63631232d44958 : q11EdgeS000G008082P07AtanShifted.hi = N3.frac (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanShifted_exact : atanS q11EdgeS000G008082P07AtanReduced = q11EdgeS000G008082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G008082P07AtanReduced q11EdgeS000G008082P07AtanRatio q11EdgeS000G008082P07AtanIndex q11EdgeS000G008082P07AtanSeries q11EdgeS000G008082P07AtanShifted
    q11EdgeS000G008082P07AtanIndex_exact q11EdgeS000G008082P07AtanRatio_exact q11EdgeS000G008082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P07AtanSeries.lo = N3.frac (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_222610b151192631
  have hBridge5 : q11EdgeS000G008082P07AtanSeries.hi = N3.frac (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_01c379569497e9d2
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G008082P07AtanSeries.lo) = N3.frac (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G008082P07AtanSeries.hi) = N3.frac (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G008082P07AtanShifted.lo = N3.frac (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3668dc5f80ea1a7c
  have hBridge17 : q11EdgeS000G008082P07AtanShifted.hi = N3.frac (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af63631232d44958
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G008082P07AtanSeries.lo) = q11EdgeS000G008082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G008082P07AtanSeries.hi) = q11EdgeS000G008082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G008082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4fde4b4b45461ac3 : q11EdgeS000G008082P07AtanPositive.lo = N3.frac (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_153d108a8b13a7ee : q11EdgeS000G008082P07AtanPositive.hi = N3.frac (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G008082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G008082P07AtanPositive_exact : atanP q11EdgeS000G008082P07AtanMagnitude = q11EdgeS000G008082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G008082P07AtanMagnitude q11EdgeS000G008082P07AtanReduced q11EdgeS000G008082P07AtanShifted q11EdgeS000G008082P07AtanPositive
    q11EdgeS000G008082P07AtanReduced_exact q11EdgeS000G008082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P07AtanMagnitude = N3.frac (800841124293127740563) (9331050118750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9331050118750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9331050118749999999 rfl
  have hInt7 : (1 : Int) * 9331050118750000000 < (800841124293127740563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 791510074174377740562 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G008082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G008082P07AtanShifted.lo = N3.frac (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3668dc5f80ea1a7c
  have hBridge24 : q11EdgeS000G008082P07AtanShifted.hi = N3.frac (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af63631232d44958
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1801394531535413742012294877982029887522494496042999424168342939576902143899984730865328793406929687346331847030700702440528078518235841090811747111304799895303 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P07AtanShifted.hi) = N3.frac (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1801394531394794578563309272817485564452905981874384979822583947662302526105763729207969367693844454151485516350244164855258021339840652132935073864138382721273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P07AtanShifted.lo) = N3.frac (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G008082P07AtanPositive.lo = N3.frac (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fde4b4b45461ac3
  have hBridge46 : q11EdgeS000G008082P07AtanPositive.hi = N3.frac (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_153d108a8b13a7ee
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G008082P07AtanShifted.hi) = q11EdgeS000G008082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G008082P07AtanShifted.lo) = q11EdgeS000G008082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G008082P07AtanValue_exact : atanI q11EdgeS000G008082P07AtanArgument = q11EdgeS000G008082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G008082P07AtanArgument q11EdgeS000G008082P07AtanMagnitude q11EdgeS000G008082P07AtanPositive q11EdgeS000G008082P07AtanValue
    q11EdgeS000G008082P07AtanMagnitude_exact q11EdgeS000G008082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P07AtanArgument = N3.frac (800841124293127740563) (9331050118750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (9331050118750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9331050118749999999 rfl
  have hInt7 : (0 : Int) * 9331050118750000000 ≤ (800841124293127740563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800841124293127740563 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G008082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G008082P07AtanPositive.lo = N3.frac (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4fde4b4b45461ac3
  have hBridge10 : q11EdgeS000G008082P07AtanPositive.hi = N3.frac (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_153d108a8b13a7ee
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1714298377820 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1846369756906869153865704584945894118114601648086461285379927266613254565074551049867047069877393376229495876364590383919537742839388762976670430208415381440112748749737951232 rfl
  have hInt13 : (4597915721723299532822056973292233479236791132487713600148564328578067014823222970390165083098347494266101923903361270156907596965423671257880796450637371765264233244524905557 : Int) * 1099511627776 < ((1714298377820 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1102627841746765056829178012926089958117371171193735783465569926904552372106420256627290956299013678947737937365928484052666083582799387625073240296853456959887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G008082P07AtanPositive.lo) = N3.frac (1714298377820) 1099511627776 := root129_rdn_cert (1714298377820 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1714298377822 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1846369773119191291607029034310303524837214247315076366164081028701192030034943992610963962833065058288051042559769219024148087217083730468921479155971253945878453218101428223 rfl
  have hInt17 : (4597915721725981630528318562946507515827328925035038120984927420517077398395031881102500505756379983572828342936687315930559689671054323248458152276457999125138453000859843499 : Int) * 1099511627776 ≤ (1714298377822 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1102627825534442919087853563561680551394758571965120702681416164816614907146027313883374063343341996889182771170749648948055739205104420132822191349297584454121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G008082P07AtanPositive.hi) = N3.frac (1714298377822) 1099511627776 := root129_rup_cert (1714298377822 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G008082P07AtanValue.lo = N3.frac (428574594455) (274877906944) := rfl
  have hBridge20 : q11EdgeS000G008082P07AtanValue.hi = N3.frac (857149188911) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1714298377820 : Int) * 274877906944 = (428574594455 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G008082P07AtanPositive.lo) = q11EdgeS000G008082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1714298377822 : Int) * 549755813888 = (857149188911 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G008082P07AtanPositive.hi) = q11EdgeS000G008082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G008082P07 : EV := ⟨⟨((-516955265689 : Rat) / 549755813888), ((-1033910531375 : Rat) / 1099511627776)⟩, ⟨((272608847745 : Rat) / 1099511627776), ((136304423873 : Rat) / 549755813888)⟩, ⟨((428574594455 : Rat) / 274877906944), ((857149188911 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G008082P07AtU_exact : edge q11EdgeS000G008082P07U q11EdgeS000G008082Y = q11EdgeS000G008082P07 := by
  refine q11Edge082_exact q11EdgeS000G008082P07U q11EdgeS000G008082Y q11EdgeS000G008082P07LogArgument q11EdgeS000G008082P07AtanArgument q11EdgeS000G008082P07LogValue q11EdgeS000G008082P07AtanValue q11EdgeS000G008082P07
    q11EdgeS000G008082P07LogArgument_exact q11EdgeS000G008082P07AtanArgument_exact q11EdgeS000G008082P07LogValue_exact q11EdgeS000G008082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G008082P07U = N3.frac (800841124293127740563) (625026565014799450625) := rfl
  have hBridge5 : q11EdgeS000G008082Y = N3.frac (14929680190000000) (1000042504023679121) := rfl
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
  have hInt17 : 0 < (625026565014799450625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625026565014799450624 rfl
  have hInt18 : (0 : Int) * 625026565014799450625 ≤ (800841124293127740563 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800841124293127740563 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G008082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000042504023679121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000042504023679120 rfl
  have hInt22 : (0 : Int) * 1000042504023679121 ≤ (14929680190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14929680190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G008082P07LogValue.lo = N3.frac (272608847745) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G008082P07LogValue.hi = N3.frac (136304423873) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272608847745 : Int) * (1099511627776 : Int) = (272608847745 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.lo) = N3.frac (272608847745) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (136304423873 : Int) * (549755813888 : Int) = (136304423873 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.hi) = N3.frac (136304423873) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G008082P07AtanValue.lo = N3.frac (428574594455) (274877906944) := rfl
  have hBridge37 : q11EdgeS000G008082P07AtanValue.hi = N3.frac (857149188911) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272608847745 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826902780031 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.lo) - (1 : Rat)) = N3.frac (-826902780031) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625026565014799450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687223975902664037486884290560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800841124293127740563 : Int) * (-826902780031 : Int) * (687223975902664037486884290560000 : Int) = (-662217752041138938419750425097453 : Int) * 625026565014799450625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.lo) - (1 : Rat))) = N3.frac (-662217752041138938419750425097453) (687223975902664037486884290560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14929680190000000 : Int) * (428574594455 : Int) * (2147574924695825117146513408 : Int) = (49988137756032010519140625 : Int) * 1000042504023679121 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS000G008082Y * q11EdgeS000G008082P07AtanValue.lo) = N3.frac (49988137756032010519140625) (2147574924695825117146513408) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687223975902664037486884290560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2147574924695825117146513408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687223975902664037486884290560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-662217752041138938419750425097453 : Int) * 2147574924695825117146513408 + (49988137756032010519140625 : Int) * 687223975902664037486884290560000) * (687223975902664037486884290560000 : Int) = (-646221547959208695053625425097453 : Int) * 687223975902664037486884290560000 * 2147574924695825117146513408 := rfl
  have hBridge57 : ((q11EdgeS000G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P07AtanValue.lo)) = N3.frac (-646221547959208695053625425097453) (687223975902664037486884290560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((136304423873 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413451390015 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.hi) - (1 : Rat)) = N3.frac (-413451390015) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625026565014799450625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (68722397590266403748688429056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800841124293127740563 : Int) * (-413451390015 : Int) * (68722397590266403748688429056000 : Int) = (-66221775204033809729545729735689 : Int) * 625026565014799450625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS000G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.hi) - (1 : Rat))) = N3.frac (-66221775204033809729545729735689) (68722397590266403748688429056000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000042504023679121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14929680190000000 : Int) * (857149188911 : Int) * (4295149849391650234293026816 : Int) = (99976275512180659164765625 : Int) * 1000042504023679121 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G008082Y * q11EdgeS000G008082P07AtanValue.hi) = N3.frac (99976275512180659164765625) (4295149849391650234293026816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (68722397590266403748688429056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295149849391650234293026816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (68722397590266403748688429056000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-66221775204033809729545729735689 : Int) * 4295149849391650234293026816 + (99976275512180659164765625 : Int) * 68722397590266403748688429056000) * (68722397590266403748688429056000 : Int) = (-64622154795838919182909479735689 : Int) * 68722397590266403748688429056000 * 4295149849391650234293026816 := rfl
  have hBridge77 : ((q11EdgeS000G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P07AtanValue.hi)) = N3.frac (-64622154795838919182909479735689) (68722397590266403748688429056000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687223975902664037486884290560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1033910531378 : Int) * 687223975902664037486884290560000 ≤ (-646221547959208695053625425097453 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669239056570957799409637730025472 rfl
  have hInt80 : (-646221547959208695053625425097453 : Int) * 1099511627776 < ((-1033910531378 : Int)+1) * 687223975902664037486884290560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17984919331706238077246560534527 rfl
  have hBridge81 : (rdn ((q11EdgeS000G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P07AtanValue.lo))) = N3.frac (-1033910531378) 1099511627776 := root129_rdn_cert (-1033910531378 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (68722397590266403748688429056000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1033910531375 : Int)-1) * 68722397590266403748688429056000 < (-64622154795838919182909479735689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19584442913698104502939430158335 rfl
  have hInt84 : (-64622154795838919182909479735689 : Int) * 1099511627776 ≤ (-1033910531375 : Int) * 68722397590266403748688429056000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49137954676568299245748998897664 rfl
  have hBridge85 : (rup ((q11EdgeS000G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P07AtanValue.hi))) = N3.frac (-1033910531375) 1099511627776 := root129_rup_cert (-1033910531375 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G008082P07.g.lo = N3.frac (-516955265689) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1033910531378 : Int) * 549755813888 = (-516955265689 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P07AtanValue.lo))) = q11EdgeS000G008082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G008082P07.g.hi = N3.frac (-1033910531375) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1033910531375 : Int) * 1099511627776 = (-1033910531375 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G008082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G008082Y * q11EdgeS000G008082P07AtanValue.hi))) = q11EdgeS000G008082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G008082P07.l.lo = N3.frac (272608847745) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272608847745 : Int) * 1099511627776 = (272608847745 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.lo) = q11EdgeS000G008082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G008082P07.l.hi = N3.frac (136304423873) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (136304423873 : Int) * 549755813888 = (136304423873 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G008082P07LogValue.hi) = q11EdgeS000G008082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G008082P07.a.lo = N3.frac (428574594455) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (428574594455 : Int) * 274877906944 = (428574594455 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS000G008082P07AtanValue.lo = q11EdgeS000G008082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G008082P07.a.hi = N3.frac (857149188911) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857149188911 : Int) * 549755813888 = (857149188911 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G008082P07AtanValue.hi = q11EdgeS000G008082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G008082P07_exact : edge (q11EdgeS000G008082X - pinnedEdge 7) q11EdgeS000G008082Y = q11EdgeS000G008082P07 := by
  rw [q11EdgeS000G008082P07U_exact]
  exact q11EdgeS000G008082P07AtU_exact

end Li2Lean.P0.Q11Data
end
