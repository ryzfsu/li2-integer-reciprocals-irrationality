/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082P07U : Rat := ((800848626351294050443 : Rat) / 625020681970440675625)
def q11EdgeS000G007082P07LogArgument : Rat := ((641426308779497058265074055012649028496249 : Rat) / 390650852890794745840230306157506469140625)
def q11EdgeS000G007082P07AtanArgument : Rat := ((800848626351294050443 : Rat) / 8233252743750000000)
theorem q11EdgeS000G007082P07U_exact : q11EdgeS000G007082X - pinnedEdge 7 = q11EdgeS000G007082P07U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625020681970440675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 32 - (36 : Int) * 5000165455763525405000) * (625020681970440675625 : Int) = (800848626351294050443 : Int) * 5000165455763525405000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G007082X - pinnedEdge 7) = N3.frac (800848626351294050443) (625020681970440675625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082P07U = N3.frac (800848626351294050443) (625020681970440675625) := rfl
  have hInt9 : (625020681970440675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625020681970440675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800848626351294050443 : Int) * 625020681970440675625 = (800848626351294050443 : Int) * 625020681970440675625 := rfl
  have hBridge12 : (q11EdgeS000G007082X - pinnedEdge 7) = q11EdgeS000G007082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082P07LogArgument_exact : q11EdgeS000G007082P07U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082P07LogArgument := by
  have hBridge1 : q11EdgeS000G007082P07U = N3.frac (800848626351294050443) (625020681970440675625) := rfl
  have hInt2 : (625020681970440675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625020681970440675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800848626351294050443 : Int) * (800848626351294050443 : Int) * (390650852890794745840230306157506469140625 : Int) = (641358522328754591361909992512649028496249 : Int) * 625020681970440675625 * 625020681970440675625 := rfl
  have hBridge6 : (q11EdgeS000G007082P07U * q11EdgeS000G007082P07U) = N3.frac (641358522328754591361909992512649028496249) (390650852890794745840230306157506469140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07U ^ 2) = (q11EdgeS000G007082P07U * q11EdgeS000G007082P07U) := pow_two q11EdgeS000G007082P07U
  have hBridge8 : (q11EdgeS000G007082P07U ^ 2) = N3.frac (641358522328754591361909992512649028496249) (390650852890794745840230306157506469140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641358522328754591361909992512649028496249 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 390650852890794745840230306157506469140625) * (390650852890794745840230306157506469140625 : Int) = (641426308779497058265074055012649028496249 : Int) * 390650852890794745840230306157506469140625 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082P07U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (641426308779497058265074055012649028496249) (390650852890794745840230306157506469140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082P07LogArgument = N3.frac (641426308779497058265074055012649028496249) (390650852890794745840230306157506469140625) := rfl
  have hInt23 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641426308779497058265074055012649028496249 : Int) * 390650852890794745840230306157506469140625 = (641426308779497058265074055012649028496249 : Int) * 390650852890794745840230306157506469140625 := rfl
  have hBridge26 : ((q11EdgeS000G007082P07U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082P07AtanArgument_exact : q11EdgeS000G007082P07U / q11EdgeS000G007082Y = q11EdgeS000G007082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G007082P07U = N3.frac (800848626351294050443) (625020681970440675625) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (625020681970440675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8233252743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800848626351294050443 : Int) * 1000033091152705081 * (8233252743750000000 : Int) = (800848626351294050443 : Int) * 625020681970440675625 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082P07U / q11EdgeS000G007082Y) = N3.frac (800848626351294050443) (8233252743750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082P07AtanArgument = N3.frac (800848626351294050443) (8233252743750000000) := rfl
  have hInt10 : (8233252743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8233252743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800848626351294050443 : Int) * 8233252743750000000 = (800848626351294050443 : Int) * 8233252743750000000 := rfl
  have hBridge13 : (q11EdgeS000G007082P07U / q11EdgeS000G007082Y) = q11EdgeS000G007082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082P07LogK : Int := 1
def q11EdgeS000G007082P07LogDown : Rat := ((902667535019 : Rat) / 1099511627776)
def q11EdgeS000G007082P07LogUp : Rat := ((225666883755 : Rat) / 274877906944)
def q11EdgeS000G007082P07LogY : Rat := ((-196844092757 : Rat) / 2002179162795)
theorem q11EdgeS000G007082P07LogK_exact : logRed q11EdgeS000G007082P07LogArgument = q11EdgeS000G007082P07LogK := by
  have hBridge1 : q11EdgeS000G007082P07LogArgument = N3.frac (641426308779497058265074055012649028496249) (390650852890794745840230306157506469140625) := rfl
  have hInt2 : (390650852890794745840230306157506469140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-53009236564925181055539215980639232402501 : Int) * 641426308779497058265074055012649028496249 + (87038128009832160880567515000566410870974 : Int) * 390650852890794745840230306157506469140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082P07LogArgument.num = (641426308779497058265074055012649028496249 : Int) ∧ q11EdgeS000G007082P07LogArgument.den = (390650852890794745840230306157506469140625 : Nat) := N3.canonical hInt2 (-53009236564925181055539215980639232402501) (87038128009832160880567515000566410870974) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641426308779497058265074055012649028496249 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641426308779497058265074055012649028496249 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641426308779497058265074055012649028496249 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390650852890794745840230306157506469140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390650852890794745840230306157506469140625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390650852890794745840230306157506469140625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641426308779497058265074055012649028496249 : Int) * 1 * (390650852890794745840230306157506469140625 : Int) = (641426308779497058265074055012649028496249 : Int) * 390650852890794745840230306157506469140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082P07LogArgument / pow2z (0 : Int)) = N3.frac (641426308779497058265074055012649028496249) (390650852890794745840230306157506469140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390650852890794745840230306157506469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390650852890794745840230306157506469140624 rfl
  have hInt41 : (4 : Int) * 390650852890794745840230306157506469140625 < (641426308779497058265074055012649028496249 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361675514775312191434300940407921208926246 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G007082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G007082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641426308779497058265074055012649028496249 : Int) - (Nat.log2 390650852890794745840230306157506469140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G007082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G007082P07LogDown_exact : rdn (q11EdgeS000G007082P07LogArgument / pow2z q11EdgeS000G007082P07LogK) = q11EdgeS000G007082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogArgument = N3.frac (641426308779497058265074055012649028496249) (390650852890794745840230306157506469140625) := rfl
  have hInt10 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781301705781589491680460612315012938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641426308779497058265074055012649028496249 : Int) * 1 * (781301705781589491680460612315012938281250 : Int) = (641426308779497058265074055012649028496249 : Int) * 390650852890794745840230306157506469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P07LogArgument / pow2z q11EdgeS000G007082P07LogK) = N3.frac (641426308779497058265074055012649028496249) (781301705781589491680460612315012938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781301705781589491680460612315012938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902667535019 : Int) * 781301705781589491680460612315012938281250 ≤ (641426308779497058265074055012649028496249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 488643140680499791230581466267427454118474 rfl
  have hInt18 : (641426308779497058265074055012649028496249 : Int) * 1099511627776 < ((902667535019 : Int)+1) * 781301705781589491680460612315012938281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292658565101089700449879146047585484162775 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082P07LogArgument / pow2z q11EdgeS000G007082P07LogK)) = N3.frac (902667535019) 1099511627776 := root129_rdn_cert (902667535019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P07LogDown = N3.frac (902667535019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902667535019 : Int) * 1099511627776 = (902667535019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082P07LogArgument / pow2z q11EdgeS000G007082P07LogK)) = q11EdgeS000G007082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P07LogUp_exact : rup (q11EdgeS000G007082P07LogArgument / pow2z q11EdgeS000G007082P07LogK) = q11EdgeS000G007082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G007082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G007082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogArgument = N3.frac (641426308779497058265074055012649028496249) (390650852890794745840230306157506469140625) := rfl
  have hInt10 : (390650852890794745840230306157506469140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781301705781589491680460612315012938281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641426308779497058265074055012649028496249 : Int) * 1 * (781301705781589491680460612315012938281250 : Int) = (641426308779497058265074055012649028496249 : Int) * 390650852890794745840230306157506469140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P07LogArgument / pow2z q11EdgeS000G007082P07LogK) = N3.frac (641426308779497058265074055012649028496249) (781301705781589491680460612315012938281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781301705781589491680460612315012938281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902667535020 : Int)-1) * 781301705781589491680460612315012938281250 < (641426308779497058265074055012649028496249 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 488643140680499791230581466267427454118473 rfl
  have hInt18 : (641426308779497058265074055012649028496249 : Int) * 1099511627776 ≤ (902667535020 : Int) * 781301705781589491680460612315012938281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292658565101089700449879146047585484162776 rfl
  have hBridge19 : (rup (q11EdgeS000G007082P07LogArgument / pow2z q11EdgeS000G007082P07LogK)) = N3.frac (902667535020) 1099511627776 := root129_rup_cert (902667535020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082P07LogUp = N3.frac (225666883755) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902667535020 : Int) * 274877906944 = (225666883755 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082P07LogArgument / pow2z q11EdgeS000G007082P07LogK)) = q11EdgeS000G007082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082P07LogY_exact : logCoordinate q11EdgeS000G007082P07LogDown = q11EdgeS000G007082P07LogY := by
  have hBridge1 : q11EdgeS000G007082P07LogDown = N3.frac (902667535019) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902667535019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-196844092757 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082P07LogDown - (1 : Rat)) = N3.frac (-196844092757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902667535019 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2002179162795 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082P07LogDown + (1 : Rat)) = N3.frac (2002179162795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-196844092757 : Int) * 1099511627776 * (2002179162795 : Int) = (-196844092757 : Int) * 1099511627776 * (2002179162795 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082P07LogDown - (1 : Rat)) / (q11EdgeS000G007082P07LogDown + (1 : Rat))) = N3.frac (-196844092757) (2002179162795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082P07LogDown = ((q11EdgeS000G007082P07LogDown - (1 : Rat)) / (q11EdgeS000G007082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082P07LogDown = N3.frac (-196844092757) (2002179162795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt23 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-196844092757 : Int) * 2002179162795 = (-196844092757 : Int) * 2002179162795 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082P07LogDown = q11EdgeS000G007082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082P07LogH0 : Rat := ((1269359727225015818239140693481558133697136290965312355601616047464103179026950105859159142973537134515389999140526190813636 : Rat) / 1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875)
def q11EdgeS000G007082P07LogH1 : Rat := ((105823288148760936594342325284131033110881244963791807096568854149582583069829232856557141249796689 : Rat) / 315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875)
def q11EdgeS000G007082P07LogH2 : Rat := ((15856542424300099469728368558260396036718712553733627900204873921954376736 : Rat) / 78734994083580506329474208051509240167573096134393776047330304975130296875)
def q11EdgeS000G007082P07LogH3 : Rat := ((2827107136441522527752698611745437013902871116089 : Rat) / 19640924431651898709035684829291651071419344511875)
def q11EdgeS000G007082P07LogH4 : Rat := ((548699552727349333494836 : Rat) / 4899548377692817581592475)
def q11EdgeS000G007082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P07LogP1 : Rat := ((38747596853326419861049 : Rat) / 4008721399930487112212025)
def q11EdgeS000G007082P07LogP2 : Rat := ((1501376261907911473970584409283281248467380401 : Rat) / 16069847262260644398301923951238623603888554600625)
def q11EdgeS000G007082P07LogP3 : Rat := ((58174722121561973435419455366683003431820154309744987607703445900649 : Rat) / 64419540613838596087751624769416651046196169564503998584179340434197515625)
def q11EdgeS000G007082P07LogP4 : Rat := ((2254130679820573590042212933356692152619206734518493993975718736298773728790485335238920801 : Rat) / 258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625)
def q11EdgeS000G007082P07LogP5 : Rat := ((87342146836402200865467881533200721815068532723397434514963092106457796954423836665147139465905799964079135780249 : Rat) / 1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625)
def q11EdgeS000G007082P07LogP6 : Rat := ((3384298293920952035531136924210008917051317699227543126606241189240910603485299380792087000101174476288201029898933752649025882778621201 : Rat) / 4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625)
theorem q11EdgeS000G007082P07LogH6_exact : hsum (q11EdgeS000G007082P07LogY ^ 2) 6 0 = q11EdgeS000G007082P07LogH6 := by
  have hBridge1 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt2 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge6 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge8 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082P07LogH5_exact : hsum (q11EdgeS000G007082P07LogY ^ 2) 5 1 = q11EdgeS000G007082P07LogH5 := by
  have hBridge1 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt2 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge6 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge8 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38747596853326419861049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4008721399930487112212025 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH6)) = q11EdgeS000G007082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 5 0 q11EdgeS000G007082P07LogH6 q11EdgeS000G007082P07LogH5 q11EdgeS000G007082P07LogH6_exact hBridge32
theorem q11EdgeS000G007082P07LogH4_exact : hsum (q11EdgeS000G007082P07LogY ^ 2) 4 2 = q11EdgeS000G007082P07LogH4 := by
  have hBridge1 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt2 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge6 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge8 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogH4 = N3.frac (548699552727349333494836) (4899548377692817581592475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44095935399235358234332275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38747596853326419861049 : Int) * (1 : Int) * (44095935399235358234332275 : Int) = (38747596853326419861049 : Int) * 4008721399930487112212025 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH5) = N3.frac (38747596853326419861049) (44095935399235358234332275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44095935399235358234332275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4899548377692817581592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44095935399235358234332275 + (38747596853326419861049 : Int) * 9) * (4899548377692817581592475 : Int) = (548699552727349333494836 : Int) * 9 * 44095935399235358234332275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH5)) = N3.frac (548699552727349333494836) (4899548377692817581592475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4899548377692817581592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4899548377692817581592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (548699552727349333494836 : Int) * 4899548377692817581592475 = (548699552727349333494836 : Int) * 4899548377692817581592475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH5)) = q11EdgeS000G007082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 4 1 q11EdgeS000G007082P07LogH5 q11EdgeS000G007082P07LogH4 q11EdgeS000G007082P07LogH5_exact hBridge32
theorem q11EdgeS000G007082P07LogH3_exact : hsum (q11EdgeS000G007082P07LogY ^ 2) 3 3 = q11EdgeS000G007082P07LogH3 := by
  have hBridge1 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt2 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge6 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge8 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogH3 = N3.frac (2827107136441522527752698611745437013902871116089) (19640924431651898709035684829291651071419344511875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P07LogH4 = N3.frac (548699552727349333494836) (4899548377692817581592475) := rfl
  have hInt19 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4899548377692817581592475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19640924431651898709035684829291651071419344511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38747596853326419861049 : Int) * (548699552727349333494836 : Int) * (19640924431651898709035684829291651071419344511875 : Int) = (21260789062679855033315064703772575128679042964 : Int) * 4008721399930487112212025 * 4899548377692817581592475 := rfl
  have hBridge23 : ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH4) = N3.frac (21260789062679855033315064703772575128679042964) (19640924431651898709035684829291651071419344511875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19640924431651898709035684829291651071419344511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19640924431651898709035684829291651071419344511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19640924431651898709035684829291651071419344511875 + (21260789062679855033315064703772575128679042964 : Int) * 7) * (19640924431651898709035684829291651071419344511875 : Int) = (2827107136441522527752698611745437013902871116089 : Int) * 7 * 19640924431651898709035684829291651071419344511875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH4)) = N3.frac (2827107136441522527752698611745437013902871116089) (19640924431651898709035684829291651071419344511875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19640924431651898709035684829291651071419344511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19640924431651898709035684829291651071419344511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2827107136441522527752698611745437013902871116089 : Int) * 19640924431651898709035684829291651071419344511875 = (2827107136441522527752698611745437013902871116089 : Int) * 19640924431651898709035684829291651071419344511875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH4)) = q11EdgeS000G007082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 3 2 q11EdgeS000G007082P07LogH4 q11EdgeS000G007082P07LogH3 q11EdgeS000G007082P07LogH4_exact hBridge32
theorem q11EdgeS000G007082P07LogH2_exact : hsum (q11EdgeS000G007082P07LogY ^ 2) 2 4 = q11EdgeS000G007082P07LogH2 := by
  have hBridge1 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt2 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge6 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge8 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogH2 = N3.frac (15856542424300099469728368558260396036718712553733627900204873921954376736) (78734994083580506329474208051509240167573096134393776047330304975130296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P07LogH3 = N3.frac (2827107136441522527752698611745437013902871116089) (19640924431651898709035684829291651071419344511875) := rfl
  have hInt19 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19640924431651898709035684829291651071419344511875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78734994083580506329474208051509240167573096134393776047330304975130296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38747596853326419861049 : Int) * (2827107136441522527752698611745437013902871116089 : Int) * (78734994083580506329474208051509240167573096134393776047330304975130296875 : Int) = (109543607583998203833526947958548003204093326854872690738812926928317361 : Int) * 4008721399930487112212025 * 19640924431651898709035684829291651071419344511875 := rfl
  have hBridge23 : ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH3) = N3.frac (109543607583998203833526947958548003204093326854872690738812926928317361) (78734994083580506329474208051509240167573096134393776047330304975130296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78734994083580506329474208051509240167573096134393776047330304975130296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (78734994083580506329474208051509240167573096134393776047330304975130296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 78734994083580506329474208051509240167573096134393776047330304975130296875 + (109543607583998203833526947958548003204093326854872690738812926928317361 : Int) * 5) * (78734994083580506329474208051509240167573096134393776047330304975130296875 : Int) = (15856542424300099469728368558260396036718712553733627900204873921954376736 : Int) * 5 * 78734994083580506329474208051509240167573096134393776047330304975130296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH3)) = N3.frac (15856542424300099469728368558260396036718712553733627900204873921954376736) (78734994083580506329474208051509240167573096134393776047330304975130296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (78734994083580506329474208051509240167573096134393776047330304975130296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (78734994083580506329474208051509240167573096134393776047330304975130296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15856542424300099469728368558260396036718712553733627900204873921954376736 : Int) * 78734994083580506329474208051509240167573096134393776047330304975130296875 = (15856542424300099469728368558260396036718712553733627900204873921954376736 : Int) * 78734994083580506329474208051509240167573096134393776047330304975130296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH3)) = q11EdgeS000G007082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 2 3 q11EdgeS000G007082P07LogH3 q11EdgeS000G007082P07LogH2 q11EdgeS000G007082P07LogH3_exact hBridge32
theorem q11EdgeS000G007082P07LogH1_exact : hsum (q11EdgeS000G007082P07LogY ^ 2) 1 5 = q11EdgeS000G007082P07LogH1 := by
  have hBridge1 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt2 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge6 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge8 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogH1 = N3.frac (105823288148760936594342325284131033110881244963791807096568854149582583069829232856557141249796689) (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P07LogH2 = N3.frac (15856542424300099469728368558260396036718712553733627900204873921954376736) (78734994083580506329474208051509240167573096134393776047330304975130296875) := rfl
  have hInt19 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (78734994083580506329474208051509240167573096134393776047330304975130296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38747596853326419861049 : Int) * (15856542424300099469728368558260396036718712553733627900204873921954376736 : Int) * (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 : Int) = (614402913344447415315691514382860281273456477928726146279939273598924720209646923132682518156064 : Int) * 4008721399930487112212025 * 78734994083580506329474208051509240167573096134393776047330304975130296875 := rfl
  have hBridge23 : ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH2) = N3.frac (614402913344447415315691514382860281273456477928726146279939273598924720209646923132682518156064) (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 + (614402913344447415315691514382860281273456477928726146279939273598924720209646923132682518156064 : Int) * 3) * (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 : Int) = (105823288148760936594342325284131033110881244963791807096568854149582583069829232856557141249796689 : Int) * 3 * 315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH2)) = N3.frac (105823288148760936594342325284131033110881244963791807096568854149582583069829232856557141249796689) (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (105823288148760936594342325284131033110881244963791807096568854149582583069829232856557141249796689 : Int) * 315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 = (105823288148760936594342325284131033110881244963791807096568854149582583069829232856557141249796689 : Int) * 315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH2)) = q11EdgeS000G007082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 1 4 q11EdgeS000G007082P07LogH2 q11EdgeS000G007082P07LogH1 q11EdgeS000G007082P07LogH2_exact hBridge32
theorem q11EdgeS000G007082P07LogH0_exact : hsum (q11EdgeS000G007082P07LogY ^ 2) 0 6 = q11EdgeS000G007082P07LogH0 := by
  have hBridge1 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt2 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge6 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge8 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082P07LogH0 = N3.frac (1269359727225015818239140693481558133697136290965312355601616047464103179026950105859159142973537134515389999140526190813636) (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082P07LogH1 = N3.frac (105823288148760936594342325284131033110881244963791807096568854149582583069829232856557141249796689) (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875) := rfl
  have hInt19 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38747596853326419861049 : Int) * (105823288148760936594342325284131033110881244963791807096568854149582583069829232856557141249796689 : Int) * (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 : Int) = (4100398106881584285645538054148742270505606538688504197793215452852808704516294156107141844758494320981507018422880266761 : Int) * 4008721399930487112212025 * 315626655706249467537079901309244518488823365457589242850866744627950975048858757800273376194921875 := rfl
  have hBridge23 : ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH1) = N3.frac (4100398106881584285645538054148742270505606538688504197793215452852808704516294156107141844758494320981507018422880266761) (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 + (4100398106881584285645538054148742270505606538688504197793215452852808704516294156107141844758494320981507018422880266761 : Int) * 1) * (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 : Int) = (1269359727225015818239140693481558133697136290965312355601616047464103179026950105859159142973537134515389999140526190813636 : Int) * 1 * 1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH1)) = N3.frac (1269359727225015818239140693481558133697136290965312355601616047464103179026950105859159142973537134515389999140526190813636) (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1269359727225015818239140693481558133697136290965312355601616047464103179026950105859159142973537134515389999140526190813636 : Int) * 1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 = (1269359727225015818239140693481558133697136290965312355601616047464103179026950105859159142973537134515389999140526190813636 : Int) * 1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082P07LogY ^ 2) * q11EdgeS000G007082P07LogH1)) = q11EdgeS000G007082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 0 5 q11EdgeS000G007082P07LogH1 q11EdgeS000G007082P07LogH0 q11EdgeS000G007082P07LogH1_exact hBridge32
theorem q11EdgeS000G007082P07LogP0_exact : (q11EdgeS000G007082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P07LogP0 := by
  have hBridge1 : q11EdgeS000G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082P07LogP1_exact : (q11EdgeS000G007082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P07LogP1 := by
  have hBridge1 : q11EdgeS000G007082P07LogP1 = N3.frac (38747596853326419861049) (4008721399930487112212025) := rfl
  have hBridge2 : q11EdgeS000G007082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt4 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge8 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge10 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38747596853326419861049 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 1 * 4008721399930487112212025 := rfl
  have hBridge15 : (q11EdgeS000G007082P07LogP0 * (q11EdgeS000G007082P07LogY ^ 2)) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38747596853326419861049 : Int) * 4008721399930487112212025 = (38747596853326419861049 : Int) * 4008721399930487112212025 := rfl
  have hBridge19 : (q11EdgeS000G007082P07LogP0 * (q11EdgeS000G007082P07LogY ^ 2)) = q11EdgeS000G007082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 0 q11EdgeS000G007082P07LogP0 q11EdgeS000G007082P07LogP1 q11EdgeS000G007082P07LogP0_exact hBridge19
theorem q11EdgeS000G007082P07LogP2_exact : (q11EdgeS000G007082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P07LogP2 := by
  have hBridge1 : q11EdgeS000G007082P07LogP2 = N3.frac (1501376261907911473970584409283281248467380401) (16069847262260644398301923951238623603888554600625) := rfl
  have hBridge2 : q11EdgeS000G007082P07LogP1 = N3.frac (38747596853326419861049) (4008721399930487112212025) := rfl
  have hBridge3 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt4 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge8 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge10 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge9.trans hBridge8
  have hInt11 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16069847262260644398301923951238623603888554600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38747596853326419861049 : Int) * (38747596853326419861049 : Int) * (16069847262260644398301923951238623603888554600625 : Int) = (1501376261907911473970584409283281248467380401 : Int) * 4008721399930487112212025 * 4008721399930487112212025 := rfl
  have hBridge15 : (q11EdgeS000G007082P07LogP1 * (q11EdgeS000G007082P07LogY ^ 2)) = N3.frac (1501376261907911473970584409283281248467380401) (16069847262260644398301923951238623603888554600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16069847262260644398301923951238623603888554600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16069847262260644398301923951238623603888554600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1501376261907911473970584409283281248467380401 : Int) * 16069847262260644398301923951238623603888554600625 = (1501376261907911473970584409283281248467380401 : Int) * 16069847262260644398301923951238623603888554600625 := rfl
  have hBridge19 : (q11EdgeS000G007082P07LogP1 * (q11EdgeS000G007082P07LogY ^ 2)) = q11EdgeS000G007082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 1 q11EdgeS000G007082P07LogP1 q11EdgeS000G007082P07LogP2 q11EdgeS000G007082P07LogP1_exact hBridge19
theorem q11EdgeS000G007082P07LogP3_exact : (q11EdgeS000G007082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P07LogP3 := by
  have hBridge1 : q11EdgeS000G007082P07LogP3 = N3.frac (58174722121561973435419455366683003431820154309744987607703445900649) (64419540613838596087751624769416651046196169564503998584179340434197515625) := rfl
  have hBridge2 : q11EdgeS000G007082P07LogP2 = N3.frac (1501376261907911473970584409283281248467380401) (16069847262260644398301923951238623603888554600625) := rfl
  have hBridge3 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt4 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge8 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge10 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge9.trans hBridge8
  have hInt11 : (16069847262260644398301923951238623603888554600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64419540613838596087751624769416651046196169564503998584179340434197515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1501376261907911473970584409283281248467380401 : Int) * (38747596853326419861049 : Int) * (64419540613838596087751624769416651046196169564503998584179340434197515625 : Int) = (58174722121561973435419455366683003431820154309744987607703445900649 : Int) * 16069847262260644398301923951238623603888554600625 * 4008721399930487112212025 := rfl
  have hBridge15 : (q11EdgeS000G007082P07LogP2 * (q11EdgeS000G007082P07LogY ^ 2)) = N3.frac (58174722121561973435419455366683003431820154309744987607703445900649) (64419540613838596087751624769416651046196169564503998584179340434197515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64419540613838596087751624769416651046196169564503998584179340434197515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64419540613838596087751624769416651046196169564503998584179340434197515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58174722121561973435419455366683003431820154309744987607703445900649 : Int) * 64419540613838596087751624769416651046196169564503998584179340434197515625 = (58174722121561973435419455366683003431820154309744987607703445900649 : Int) * 64419540613838596087751624769416651046196169564503998584179340434197515625 := rfl
  have hBridge19 : (q11EdgeS000G007082P07LogP2 * (q11EdgeS000G007082P07LogY ^ 2)) = q11EdgeS000G007082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 2 q11EdgeS000G007082P07LogP2 q11EdgeS000G007082P07LogP3 q11EdgeS000G007082P07LogP2_exact hBridge19
theorem q11EdgeS000G007082P07LogP4_exact : (q11EdgeS000G007082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P07LogP4 := by
  have hBridge1 : q11EdgeS000G007082P07LogP4 = N3.frac (2254130679820573590042212933356692152619206734518493993975718736298773728790485335238920801) (258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625) := rfl
  have hBridge2 : q11EdgeS000G007082P07LogP3 = N3.frac (58174722121561973435419455366683003431820154309744987607703445900649) (64419540613838596087751624769416651046196169564503998584179340434197515625) := rfl
  have hBridge3 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt4 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge8 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge10 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge9.trans hBridge8
  have hInt11 : (64419540613838596087751624769416651046196169564503998584179340434197515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (58174722121561973435419455366683003431820154309744987607703445900649 : Int) * (38747596853326419861049 : Int) * (258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625 : Int) = (2254130679820573590042212933356692152619206734518493993975718736298773728790485335238920801 : Int) * 64419540613838596087751624769416651046196169564503998584179340434197515625 * 4008721399930487112212025 := rfl
  have hBridge15 : (q11EdgeS000G007082P07LogP3 * (q11EdgeS000G007082P07LogY ^ 2)) = N3.frac (2254130679820573590042212933356692152619206734518493993975718736298773728790485335238920801) (258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2254130679820573590042212933356692152619206734518493993975718736298773728790485335238920801 : Int) * 258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625 = (2254130679820573590042212933356692152619206734518493993975718736298773728790485335238920801 : Int) * 258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625 := rfl
  have hBridge19 : (q11EdgeS000G007082P07LogP3 * (q11EdgeS000G007082P07LogY ^ 2)) = q11EdgeS000G007082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 3 q11EdgeS000G007082P07LogP3 q11EdgeS000G007082P07LogP4 q11EdgeS000G007082P07LogP3_exact hBridge19
theorem q11EdgeS000G007082P07LogP5_exact : (q11EdgeS000G007082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P07LogP5 := by
  have hBridge1 : q11EdgeS000G007082P07LogP5 = N3.frac (87342146836402200865467881533200721815068532723397434514963092106457796954423836665147139465905799964079135780249) (1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625) := rfl
  have hBridge2 : q11EdgeS000G007082P07LogP4 = N3.frac (2254130679820573590042212933356692152619206734518493993975718736298773728790485335238920801) (258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625) := rfl
  have hBridge3 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt4 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge8 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge10 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge9.trans hBridge8
  have hInt11 : (258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2254130679820573590042212933356692152619206734518493993975718736298773728790485335238920801 : Int) * (38747596853326419861049 : Int) * (1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625 : Int) = (87342146836402200865467881533200721815068532723397434514963092106457796954423836665147139465905799964079135780249 : Int) * 258239991032385927984883555616654606036310026283482107787072791059232615949066256382041853250390625 * 4008721399930487112212025 := rfl
  have hBridge15 : (q11EdgeS000G007082P07LogP4 * (q11EdgeS000G007082P07LogY ^ 2)) = N3.frac (87342146836402200865467881533200721815068532723397434514963092106457796954423836665147139465905799964079135780249) (1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (87342146836402200865467881533200721815068532723397434514963092106457796954423836665147139465905799964079135780249 : Int) * 1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625 = (87342146836402200865467881533200721815068532723397434514963092106457796954423836665147139465905799964079135780249 : Int) * 1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625 := rfl
  have hBridge19 : (q11EdgeS000G007082P07LogP4 * (q11EdgeS000G007082P07LogY ^ 2)) = q11EdgeS000G007082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 4 q11EdgeS000G007082P07LogP4 q11EdgeS000G007082P07LogP5 q11EdgeS000G007082P07LogP4_exact hBridge19
theorem q11EdgeS000G007082P07LogP6_exact : (q11EdgeS000G007082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P07LogP6 := by
  have hBridge1 : q11EdgeS000G007082P07LogP6 = N3.frac (3384298293920952035531136924210008917051317699227543126606241189240910603485299380792087000101174476288201029898933752649025882778621201) (4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625) := rfl
  have hBridge2 : q11EdgeS000G007082P07LogP5 = N3.frac (87342146836402200865467881533200721815068532723397434514963092106457796954423836665147139465905799964079135780249) (1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625) := rfl
  have hBridge3 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hInt4 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge8 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge10 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge9.trans hBridge8
  have hInt11 : (1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (87342146836402200865467881533200721815068532723397434514963092106457796954423836665147139465905799964079135780249 : Int) * (38747596853326419861049 : Int) * (4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625 : Int) = (3384298293920952035531136924210008917051317699227543126606241189240910603485299380792087000101174476288201029898933752649025882778621201 : Int) * 1035212178369382555052859672622425865712697832712692242057673226191023030263809482302497091832637069249970584463539072265625 * 4008721399930487112212025 := rfl
  have hBridge15 : (q11EdgeS000G007082P07LogP5 * (q11EdgeS000G007082P07LogY ^ 2)) = N3.frac (3384298293920952035531136924210008917051317699227543126606241189240910603485299380792087000101174476288201029898933752649025882778621201) (4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3384298293920952035531136924210008917051317699227543126606241189240910603485299380792087000101174476288201029898933752649025882778621201 : Int) * 4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625 = (3384298293920952035531136924210008917051317699227543126606241189240910603485299380792087000101174476288201029898933752649025882778621201 : Int) * 4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625 := rfl
  have hBridge19 : (q11EdgeS000G007082P07LogP5 * (q11EdgeS000G007082P07LogY ^ 2)) = q11EdgeS000G007082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07LogY ^ 2) 5 q11EdgeS000G007082P07LogP5 q11EdgeS000G007082P07LogP6 q11EdgeS000G007082P07LogP5_exact hBridge19
def q11EdgeS000G007082P07LogPositive : QI := ⟨((272612969317 : Rat) / 549755813888), ((545225938637 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P07LogPositive_exact : logPos q11EdgeS000G007082P07LogArgument q11EdgeS000G007082P07LogK = q11EdgeS000G007082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082P07LogArgument q11EdgeS000G007082P07LogK q11EdgeS000G007082P07LogDown q11EdgeS000G007082P07LogUp q11EdgeS000G007082P07LogY q11EdgeS000G007082P07LogH0 q11EdgeS000G007082P07LogP6 q11EdgeS000G007082P07LogPositive
    q11EdgeS000G007082P07LogDown_exact q11EdgeS000G007082P07LogUp_exact q11EdgeS000G007082P07LogY_exact q11EdgeS000G007082P07LogH0_exact q11EdgeS000G007082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P07LogDown = N3.frac (902667535019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P07LogUp = N3.frac (225666883755) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G007082P07LogY = N3.frac (-196844092757) (2002179162795) := rfl
  have hBridge7 : q11EdgeS000G007082P07LogH0 = N3.frac (1269359727225015818239140693481558133697136290965312355601616047464103179026950105859159142973537134515389999140526190813636) (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875) := rfl
  have hBridge8 : q11EdgeS000G007082P07LogP6 = N3.frac (3384298293920952035531136924210008917051317699227543126606241189240910603485299380792087000101174476288201029898933752649025882778621201) (4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902667535019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902667535018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2002179162795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2002179162794 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-196844092757 : Int) * 1 < (0 : Int) * 2002179162795 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196844092756 rfl
  have hBridge16 : q11EdgeS000G007082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G007082P07LogY) = N3.frac (196844092757) (2002179162795) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-196844092757) (2002179162795))
  have hInt18 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-196844092757 : Int) * (1269359727225015818239140693481558133697136290965312355601616047464103179026950105859159142973537134515389999140526190813636 : Int) * (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 : Int) = (-249865963887881231936257663075657134538366903404046886395522677786123640800199543640551291517507568502931415234847887782307246084434452 : Int) * 2002179162795 * 1265259329118134233953495155427409391426630684426623851403822832011250370322433811703052001128778640194408492122103310546875 := rfl
  have hBridge22 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0) = N3.frac (-249865963887881231936257663075657134538366903404046886395522677786123640800199543640551291517507568502931415234847887782307246084434452) (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-249865963887881231936257663075657134538366903404046886395522677786123640800199543640551291517507568502931415234847887782307246084434452 : Int) * (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 : Int) = (-499731927775762463872515326151314269076733806808093772791045355572247281600399087281102583035015137005862830469695775564614492168868904 : Int) * 1 * 2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) = N3.frac (-499731927775762463872515326151314269076733806808093772791045355572247281600399087281102583035015137005862830469695775564614492168868904) (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8308797683822166346996498567322803624150671794681206410697255724037093650145541064429353696869323757137965221708438883508015048377774776689247488303807373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196844092757 : Int) * (3384298293920952035531136924210008917051317699227543126606241189240910603485299380792087000101174476288201029898933752649025882778621201 : Int) * (8308797683822166346996498567322803624150671794681206410697255724037093650145541064429353696869323757137965221708438883508015048377774776689247488303807373046875 : Int) = (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157 : Int) * 2002179162795 * 4149877212898000365235340650778737755528381270325169481905109342019279153420843632503944224462310180955938161865890024093973903431857574922119140625 := rfl
  have hBridge32 : ((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) = N3.frac (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157) (8308797683822166346996498567322803624150671794681206410697255724037093650145541064429353696869323757137965221708438883508015048377774776689247488303807373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2002179162795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-196844092757 : Int) * (-196844092757 : Int) * (4008721399930487112212025 : Int) = (38747596853326419861049 : Int) * 2002179162795 * 2002179162795 := rfl
  have hBridge37 : (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) = N3.frac (38747596853326419861049) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G007082P07LogY ^ 2) = (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogY) := pow_two q11EdgeS000G007082P07LogY
  have hBridge39 : (q11EdgeS000G007082P07LogY ^ 2) = N3.frac (38747596853326419861049) (4008721399930487112212025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4008721399930487112212025 - (38747596853326419861049 : Int) * 1) * (4008721399930487112212025 : Int) = (3969973803077160692350976 : Int) * 1 * 4008721399930487112212025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2)) = N3.frac (3969973803077160692350976) (4008721399930487112212025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8308797683822166346996498567322803624150671794681206410697255724037093650145541064429353696869323757137965221708438883508015048377774776689247488303807373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4008721399930487112212025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8228486304988462339975974183754670985047633463195902804226708946879748889576329833578859627374426654502967162122421134854844644684477638199948922060800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3969973803077160692350976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157 : Int) * 4008721399930487112212025 * (8228486304988462339975974183754670985047633463195902804226708946879748889576329833578859627374426654502967162122421134854844644684477638199948922060800000000000 : Int) = (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157 : Int) * 8308797683822166346996498567322803624150671794681206410697255724037093650145541064429353696869323757137965221708438883508015048377774776689247488303807373046875 * (3969973803077160692350976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))) = N3.frac (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157) (8228486304988462339975974183754670985047633463195902804226708946879748889576329833578859627374426654502967162122421134854844644684477638199948922060800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8228486304988462339975974183754670985047633463195902804226708946879748889576329833578859627374426654502967162122421134854844644684477638199948922060800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157 : Int) * (4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000 : Int) = (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157 : Int) * 1 * 8228486304988462339975974183754670985047633463195902804226708946879748889576329833578859627374426654502967162122421134854844644684477638199948922060800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2)))) = N3.frac (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157) (4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G007082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G007082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G007082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G007082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((225666883755 : Int) * 1099511627776 - (902667535019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G007082P07LogUp - q11EdgeS000G007082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902667535019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902667535019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902667535019 : Int) = (1 : Int) * 1099511627776 * (902667535019 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G007082P07LogUp - q11EdgeS000G007082P07LogDown) / q11EdgeS000G007082P07LogDown) = N3.frac (1) (902667535019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9051334935487308573973571602130138083552396809515493084649379841567723778533962816936745590111869319953263878334663248340329109152925402019943814266880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-499731927775762463872515326151314269076733806808093772791045355572247281600399087281102583035015137005862830469695775564614492168868904 : Int) * 4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000 - (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157 : Int) * 2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625) * (9051334935487308573973571602130138083552396809515493084649379841567723778533962816936745590111869319953263878334663248340329109152925402019943814266880000000000 : Int) = (-1785530395649387825395546039953552721977394427073057449136274934423148792364593107584590158367518857481020469290529618227166467428251295907117709329333914035819 : Int) * 2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 * 4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) = N3.frac (-1785530395649387825395546039953552721977394427073057449136274934423148792364593107584590158367518857481020469290529618227166467428251295907117709329333914035819) (9051334935487308573973571602130138083552396809515493084649379841567723778533962816936745590111869319953263878334663248340329109152925402019943814266880000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G007082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9051334935487308573973571602130138083552396809515493084649379841567723778533962816936745590111869319953263878334663248340329109152925402019943814266880000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1785530395649387825395546039953552721977394427073057449136274934423148792364593107584590158367518857481020469290529618227166467428251295907117709329333914035819 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 9051334935487308573973571602130138083552396809515493084649379841567723778533962816936745590111869319953263878334663248340329109152925402019943814266880000000000) * (441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 : Int) = (219159028085321024391230431822325345096822186971644823185256854328500316996531703258376927635194247253188625086841065573375233892648194824102511244774134826523647490977 : Int) * 9051334935487308573973571602130138083552396809515493084649379841567723778533962816936745590111869319953263878334663248340329109152925402019943814266880000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) + ((q11EdgeS000G007082P07LogK : Rat) * L2.lo)) = N3.frac (219159028085321024391230431822325345096822186971644823185256854328500316996531703258376927635194247253188625086841065573375233892648194824102511244774134826523647490977) (441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-499731927775762463872515326151314269076733806808093772791045355572247281600399087281102583035015137005862830469695775564614492168868904 : Int) * 4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000 + (666179127285932731707839076470862674215846700115822326462896735270051797251605118798552237579529456995115540594088645941842945335368720586210741157 : Int) * 2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625) * (45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000 : Int) = (-8927651978232283186177439679670191150204613156532538618278826580933560233647024398383415479224026138178352698398755549242762386930535934738210434793772933873641 : Int) * 2533275864292309366189437593257738935722291874412955587412084483258791192473304243322417328766367412805319330797271159225240081103515625 * 4114243152494231169987987091877335492523816731597951402113354473439874444788164916789429813687213327251483581061210567427422322342238819099974461030400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) = N3.frac (-8927651978232283186177439679670191150204613156532538618278826580933560233647024398383415479224026138178352698398755549242762386930535934738210434793772933873641) (45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902667535019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8927651978232283186177439679670191150204613156532538618278826580933560233647024398383415479224026138178352698398755549242762386930535934738210434793772933873641 : Int) * 902667535019 + (1 : Int) * 45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000) * (45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000 : Int) = (-8927651978182146593332673253451243001246879038413883740762573575611464438868364502531644011600013195178576927485746497970827427768041095127436989776172933873641 : Int) * 45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000 * 902667535019 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) + ((q11EdgeS000G007082P07LogUp - q11EdgeS000G007082P07LogDown) / q11EdgeS000G007082P07LogDown)) = N3.frac (-8927651978182146593332673253451243001246879038413883740762573575611464438868364502531644011600013195178576927485746497970827427768041095127436989776172933873641) (45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G007082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-8927651978182146593332673253451243001246879038413883740762573575611464438868364502531644011600013195178576927485746497970827427768041095127436989776172933873641 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000) * (441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 : Int) = (219159028085953763978049900777344457904536649422446133686590478162014545398659124494696706923575603760134026912206895063265577923555311041386233924620436226089601778783 : Int) * 45256674677436542869867858010650690417761984047577465423246899207838618892669814084683727950559346599766319391673316241701645545764627010099719071334400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) + ((q11EdgeS000G007082P07LogUp - q11EdgeS000G007082P07LogDown) / q11EdgeS000G007082P07LogDown)) + ((q11EdgeS000G007082P07LogK : Rat) * L2.hi)) = N3.frac (219159028085953763978049900777344457904536649422446133686590478162014545398659124494696706923575603760134026912206895063265577923555311041386233924620436226089601778783) (441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545225938634 : Int) * 441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 ≤ (219159028085321024391230431822325345096822186971644823185256854328500316996531703258376927635194247253188625086841065573375233892648194824102511244774134826523647490977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 384546436834729761417069930215292399930125558884622383525440710510202410070717885469137298818818778485558860785555585392099686445520677968364647069107032160939542577152 rfl
  have hInt115 : (219159028085321024391230431822325345096822186971644823185256854328500316996531703258376927635194247253188625086841065573375233892648194824102511244774134826523647490977 : Int) * 1099511627776 < ((545225938634 : Int)+1) * 441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57413276812111477546483370669968248680831316580001302248454789566346602553010767701602231948362340652784102023754143530767945837337007677140421986892967839060457422847 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) + ((q11EdgeS000G007082P07LogK : Rat) * L2.lo))) = N3.frac (545225938634) 1099511627776 := root129_rdn_cert (545225938634 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545225938637 : Int)-1) * 441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 < (219159028085953763978049900777344457904536649422446133686590478162014545398659124494696706923575603760134026912206895063265577923555311041386233924620436226089601778783 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196331542603235268870925776846269402205591032830710372005748203236876809734451476160894454486964750775257804284732028713693027807438935624130270286976411017321390276607 rfl
  have hInt119 : (219159028085953763978049900777344457904536649422446133686590478162014545398659124494696706923575603760134026912206895063265577923555311041386233924620436226089601778783 : Int) * 1099511627776 ≤ (545225938637 : Int) * 441959713646841238963553300885260648610956875464623685773895500076549012623728653170739530767181119138342962809309728922867632282857685645505069056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 245628171043605970092627524038991246405365842633913313768147296839672202889277177009845076280216368363085158524577700209174604475418750021374798769023588982678609723392 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) + ((q11EdgeS000G007082P07LogUp - q11EdgeS000G007082P07LogDown) / q11EdgeS000G007082P07LogDown)) + ((q11EdgeS000G007082P07LogK : Rat) * L2.hi))) = N3.frac (545225938637) 1099511627776 := root129_rup_cert (545225938637 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G007082P07LogPositive.lo = N3.frac (272612969317) (549755813888) := rfl
  have hBridge122 : q11EdgeS000G007082P07LogPositive.hi = N3.frac (545225938637) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545225938634 : Int) * 549755813888 = (272612969317 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) + ((q11EdgeS000G007082P07LogK : Rat) * L2.lo))) = q11EdgeS000G007082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545225938637 : Int) * 1099511627776 = (545225938637 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G007082P07LogY * q11EdgeS000G007082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G007082P07LogY) * q11EdgeS000G007082P07LogP6) / ((1 : Rat) - (q11EdgeS000G007082P07LogY ^ 2))))) + ((q11EdgeS000G007082P07LogUp - q11EdgeS000G007082P07LogDown) / q11EdgeS000G007082P07LogDown)) + ((q11EdgeS000G007082P07LogK : Rat) * L2.hi))) = q11EdgeS000G007082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G007082P07LogValue : QI := ⟨((272612969317 : Rat) / 549755813888), ((545225938637 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082P07LogValue_exact : logI q11EdgeS000G007082P07LogArgument = q11EdgeS000G007082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082P07LogArgument q11EdgeS000G007082P07LogK q11EdgeS000G007082P07LogPositive q11EdgeS000G007082P07LogValue q11EdgeS000G007082P07LogK_exact q11EdgeS000G007082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P07LogArgument = N3.frac (641426308779497058265074055012649028496249) (390650852890794745840230306157506469140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390650852890794745840230306157506469140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390650852890794745840230306157506469140624 rfl
  have hInt7 : (0 : Int) * 390650852890794745840230306157506469140625 < (641426308779497058265074055012649028496249 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641426308779497058265074055012649028496248 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P07LogPositive.lo = N3.frac (272612969317) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G007082P07LogPositive.hi = N3.frac (545225938637) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082P07LogValue.lo = N3.frac (272612969317) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G007082P07LogValue.hi = N3.frac (545225938637) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (272612969317 : Int) * 549755813888 = (272612969317 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G007082P07LogPositive.lo = q11EdgeS000G007082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (545225938637 : Int) * 1099511627776 = (545225938637 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082P07LogPositive.hi = q11EdgeS000G007082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082P07AtanMagnitude : Rat := ((800848626351294050443 : Rat) / 8233252743750000000)
def q11EdgeS000G007082P07AtanReduced : Rat := ((8233252743750000000 : Rat) / 800848626351294050443)
def q11EdgeS000G007082P07AtanRatio : Rat := ((8233252743750000000 : Rat) / 800848626351294050443)
def q11EdgeS000G007082P07AtanDown : Rat := ((11303705629 : Rat) / 1099511627776)
def q11EdgeS000G007082P07AtanUp : Rat := ((5651852815 : Rat) / 549755813888)
def q11EdgeS000G007082P07AtanIndex : Nat := 0
theorem q11EdgeS000G007082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082P07AtanArgument = q11EdgeS000G007082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082P07AtanArgument = N3.frac (800848626351294050443) (8233252743750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8233252743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8233252743749999999 rfl
  have hInt5 : (0 : Int) * 8233252743750000000 ≤ (800848626351294050443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800848626351294050443 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082P07AtanMagnitude = N3.frac (800848626351294050443) (8233252743750000000) := rfl
  have hInt8 : (8233252743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8233252743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800848626351294050443 : Int) * 8233252743750000000 = (800848626351294050443 : Int) * 8233252743750000000 := rfl
  have hBridge11 : q11EdgeS000G007082P07AtanArgument = q11EdgeS000G007082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082P07AtanMagnitude = q11EdgeS000G007082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G007082P07AtanMagnitude = N3.frac (800848626351294050443) (8233252743750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8233252743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8233252743749999999 rfl
  have hInt5 : (1 : Int) * 8233252743750000000 < (800848626351294050443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792615373607544050442 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8233252743750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8233252743750000000 * (800848626351294050443 : Int) = (8233252743750000000 : Int) * 1 * (800848626351294050443 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082P07AtanMagnitude) = N3.frac (8233252743750000000) (800848626351294050443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082P07AtanReduced = N3.frac (8233252743750000000) (800848626351294050443) := rfl
  have hInt14 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8233252743750000000 : Int) * 800848626351294050443 = (8233252743750000000 : Int) * 800848626351294050443 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082P07AtanMagnitude) = q11EdgeS000G007082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082P07AtanIndex_exact : atIdx q11EdgeS000G007082P07AtanReduced = q11EdgeS000G007082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G007082P07AtanReduced = N3.frac (8233252743750000000) (800848626351294050443) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800848626351294050443 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800848626351294050442 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8233252743750000000 : Int) * 8 < (1 : Int) * 800848626351294050443 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734982604401294050442 rfl
  have hBridge13 : q11EdgeS000G007082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082P07AtanIndex]
theorem q11EdgeS000G007082P07AtanRatio_exact : (q11EdgeS000G007082P07AtanReduced - (q11EdgeS000G007082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082P07AtanReduced * ((q11EdgeS000G007082P07AtanIndex : Rat) / 4)) = q11EdgeS000G007082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G007082P07AtanReduced = N3.frac (8233252743750000000) (800848626351294050443) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8233252743750000000 : Int) * 1 - (0 : Int) * 800848626351294050443) * (800848626351294050443 : Int) = (8233252743750000000 : Int) * 800848626351294050443 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082P07AtanReduced - ((q11EdgeS000G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (8233252743750000000) (800848626351294050443) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8233252743750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800848626351294050443 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082P07AtanReduced * ((q11EdgeS000G007082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082P07AtanReduced * ((q11EdgeS000G007082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8233252743750000000 : Int) * 1 * (800848626351294050443 : Int) = (8233252743750000000 : Int) * 800848626351294050443 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P07AtanReduced - ((q11EdgeS000G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P07AtanReduced * ((q11EdgeS000G007082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8233252743750000000) (800848626351294050443) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082P07AtanRatio = N3.frac (8233252743750000000) (800848626351294050443) := rfl
  have hInt35 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800848626351294050443 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8233252743750000000 : Int) * 800848626351294050443 = (8233252743750000000 : Int) * 800848626351294050443 := rfl
  have hBridge38 : ((q11EdgeS000G007082P07AtanReduced - ((q11EdgeS000G007082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082P07AtanReduced * ((q11EdgeS000G007082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082P07AtanDown_exact : rdn q11EdgeS000G007082P07AtanRatio = q11EdgeS000G007082P07AtanDown := by
  have hBridge1 : q11EdgeS000G007082P07AtanRatio = N3.frac (8233252743750000000) (800848626351294050443) := rfl
  have hInt2 : 0 < (800848626351294050443 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (11303705629 : Int) * 800848626351294050443 ≤ (8233252743750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 507740420973250956353 rfl
  have hInt4 : (8233252743750000000 : Int) * 1099511627776 < ((11303705629 : Int)+1) * 800848626351294050443 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293108205378043094089 rfl
  have hBridge5 : (rdn q11EdgeS000G007082P07AtanRatio) = N3.frac (11303705629) 1099511627776 := root129_rdn_cert (11303705629 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11303705629 : Int) * 1099511627776 = (11303705629 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082P07AtanRatio) = q11EdgeS000G007082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082P07AtanUp_exact : rup q11EdgeS000G007082P07AtanRatio = q11EdgeS000G007082P07AtanUp := by
  have hBridge1 : q11EdgeS000G007082P07AtanRatio = N3.frac (8233252743750000000) (800848626351294050443) := rfl
  have hInt2 : 0 < (800848626351294050443 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((11303705630 : Int)-1) * 800848626351294050443 < (8233252743750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 507740420973250956352 rfl
  have hInt4 : (8233252743750000000 : Int) * 1099511627776 ≤ (11303705630 : Int) * 800848626351294050443 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293108205378043094090 rfl
  have hBridge5 : (rup q11EdgeS000G007082P07AtanRatio) = N3.frac (11303705630) 1099511627776 := root129_rup_cert (11303705630 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082P07AtanUp = N3.frac (5651852815) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11303705630 : Int) * 549755813888 = (5651852815 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082P07AtanRatio) = q11EdgeS000G007082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082P07AtanH0 : Rat := ((8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G007082P07AtanH1 : Rat := ((2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G007082P07AtanH2 : Rat := ((1224332586416929038317063943585601526140930537974216066950426305042206479293 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G007082P07AtanH3 : Rat := ((144676769011407608656815939425834696846540939901295 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G007082P07AtanH4 : Rat := ((13297034051912397145197167 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G007082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082P07AtanP1 : Rat := ((127773760947086285641 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G007082P07AtanP2 : Rat := ((16326133986563152418541592769265842780881 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G007082P07AtanP3 : Rat := ((2086051541189221058181540851870212085794031664398060539629721 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G007082P07AtanP4 : Rat := ((266542650947212451875617129176275109467208163864775003057218674483124543379136161 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G007082P07AtanP5 : Rat := ((34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G007082P07AtanP6 : Rat := ((4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G007082P07AtanH6_exact : hsum (-q11EdgeS000G007082P07AtanDown ^ 2) 6 0 = q11EdgeS000G007082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge8 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (-127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082P07AtanH5_exact : hsum (-q11EdgeS000G007082P07AtanDown ^ 2) 5 1 = q11EdgeS000G007082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge8 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (-127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-127773760947086285641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH6)) = q11EdgeS000G007082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P07AtanDown ^ 2) 5 0 q11EdgeS000G007082P07AtanH6 q11EdgeS000G007082P07AtanH5 q11EdgeS000G007082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_16a89f6c2b8b3510 : q11EdgeS000G007082P07AtanH4 = N3.frac (13297034051912397145197167) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanH4_exact : hsum (-q11EdgeS000G007082P07AtanDown ^ 2) 4 2 = q11EdgeS000G007082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge8 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (-127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P07AtanH4 = N3.frac (13297034051912397145197167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16a89f6c2b8b3510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-127773760947086285641 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-127773760947086285641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH5) = N3.frac (-127773760947086285641) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-127773760947086285641 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297034051912397145197167 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH5)) = N3.frac (13297034051912397145197167) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297034051912397145197167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297034051912397145197167 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH5)) = q11EdgeS000G007082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P07AtanDown ^ 2) 4 1 q11EdgeS000G007082P07AtanH5 q11EdgeS000G007082P07AtanH4 q11EdgeS000G007082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_598abcef237dc1b4 : q11EdgeS000G007082P07AtanH3 = N3.frac (144676769011407608656815939425834696846540939901295) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanH3_exact : hsum (-q11EdgeS000G007082P07AtanDown ^ 2) 3 3 = q11EdgeS000G007082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge8 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (-127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P07AtanH3 = N3.frac (144676769011407608656815939425834696846540939901295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_598abcef237dc1b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P07AtanH4 = N3.frac (13297034051912397145197167) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_16a89f6c2b8b3510
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-127773760947086285641 : Int) * (13297034051912397145197167 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-1699012050254320764122716153903157056625979047 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH4) = N3.frac (-1699012050254320764122716153903157056625979047) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-1699012050254320764122716153903157056625979047 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144676769011407608656815939425834696846540939901295 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH4)) = N3.frac (144676769011407608656815939425834696846540939901295) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144676769011407608656815939425834696846540939901295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144676769011407608656815939425834696846540939901295 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH4)) = q11EdgeS000G007082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P07AtanDown ^ 2) 3 2 q11EdgeS000G007082P07AtanH4 q11EdgeS000G007082P07AtanH3 q11EdgeS000G007082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_094e5d306de46f6f : q11EdgeS000G007082P07AtanH2 = N3.frac (1224332586416929038317063943585601526140930537974216066950426305042206479293) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanH2_exact : hsum (-q11EdgeS000G007082P07AtanDown ^ 2) 2 4 = q11EdgeS000G007082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge8 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (-127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P07AtanH2 = N3.frac (1224332586416929038317063943585601526140930537974216066950426305042206479293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_094e5d306de46f6f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P07AtanH3 = N3.frac (144676769011407608656815939425834696846540939901295) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_598abcef237dc1b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-127773760947086285641 : Int) * (144676769011407608656815939425834696846540939901295 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-18485894898260416832244885848201065503160512117574205569358490715805095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH3) = N3.frac (-18485894898260416832244885848201065503160512117574205569358490715805095) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-18485894898260416832244885848201065503160512117574205569358490715805095 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224332586416929038317063943585601526140930537974216066950426305042206479293 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH3)) = N3.frac (1224332586416929038317063943585601526140930537974216066950426305042206479293) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224332586416929038317063943585601526140930537974216066950426305042206479293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224332586416929038317063943585601526140930537974216066950426305042206479293 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH3)) = q11EdgeS000G007082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P07AtanDown ^ 2) 2 3 q11EdgeS000G007082P07AtanH3 q11EdgeS000G007082P07AtanH2 q11EdgeS000G007082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d2c776515b4155e : q11EdgeS000G007082P07AtanH1 = N3.frac (2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanH1_exact : hsum (-q11EdgeS000G007082P07AtanDown ^ 2) 1 5 = q11EdgeS000G007082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge8 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (-127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P07AtanH1 = N3.frac (2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d2c776515b4155e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P07AtanH2 = N3.frac (1224332586416929038317063943585601526140930537974216066950426305042206479293) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_094e5d306de46f6f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-127773760947086285641 : Int) * (1224332586416929038317063943585601526140930537974216066950426305042206479293 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-156437579216564552537803304133942444855939901457303237836055898075012707879552115888591149731813 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH2) = N3.frac (-156437579216564552537803304133942444855939901457303237836055898075012707879552115888591149731813) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-156437579216564552537803304133942444855939901457303237836055898075012707879552115888591149731813 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH2)) = N3.frac (2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH2)) = q11EdgeS000G007082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P07AtanDown ^ 2) 1 4 q11EdgeS000G007082P07AtanH2 q11EdgeS000G007082P07AtanH1 q11EdgeS000G007082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_931045f480708e53 : q11EdgeS000G007082P07AtanH0 = N3.frac (8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanH0_exact : hsum (-q11EdgeS000G007082P07AtanDown ^ 2) 0 6 = q11EdgeS000G007082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge8 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (-127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082P07AtanH0 = N3.frac (8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_931045f480708e53
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082P07AtanH1 = N3.frac (2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1d2c776515b4155e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-127773760947086285641 : Int) * (2466908588909434580613712267321698749921267783420476646050997001136588770568760283160632619262013467 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-315206188317628048325154127848739916354764220959786408247541507394170421260629553937336629310482832981871205027950727347 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH1) = N3.frac (-315206188317628048325154127848739916354764220959786408247541507394170421260629553937336629310482832981871205027950727347) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-315206188317628048325154127848739916354764220959786408247541507394170421260629553937336629310482832981871205027950727347 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH1)) = N3.frac (8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082P07AtanDown ^ 2)) * q11EdgeS000G007082P07AtanH1)) = q11EdgeS000G007082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082P07AtanDown ^ 2) 0 5 q11EdgeS000G007082P07AtanH1 q11EdgeS000G007082P07AtanH0 q11EdgeS000G007082P07AtanH1_exact hBridge33
theorem q11EdgeS000G007082P07AtanP0_exact : (q11EdgeS000G007082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_80a78d197acd5f4f : q11EdgeS000G007082P07AtanP1 = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanP1_exact : (q11EdgeS000G007082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G007082P07AtanP1 = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80a78d197acd5f4f
  have hBridge2 : q11EdgeS000G007082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge10 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (127773760947086285641 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P07AtanP0 * (q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (127773760947086285641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (127773760947086285641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P07AtanP0 * (q11EdgeS000G007082P07AtanDown ^ 2)) = q11EdgeS000G007082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07AtanDown ^ 2) 0 q11EdgeS000G007082P07AtanP0 q11EdgeS000G007082P07AtanP1 q11EdgeS000G007082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_091ea87bc530cdde : q11EdgeS000G007082P07AtanP2 = N3.frac (16326133986563152418541592769265842780881) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanP2_exact : (q11EdgeS000G007082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G007082P07AtanP2 = N3.frac (16326133986563152418541592769265842780881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_091ea87bc530cdde
  have hBridge2 : q11EdgeS000G007082P07AtanP1 = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_80a78d197acd5f4f
  have hBridge3 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge10 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (127773760947086285641 : Int) * (127773760947086285641 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (16326133986563152418541592769265842780881 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P07AtanP1 * (q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (16326133986563152418541592769265842780881) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16326133986563152418541592769265842780881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (16326133986563152418541592769265842780881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P07AtanP1 * (q11EdgeS000G007082P07AtanDown ^ 2)) = q11EdgeS000G007082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07AtanDown ^ 2) 1 q11EdgeS000G007082P07AtanP1 q11EdgeS000G007082P07AtanP2 q11EdgeS000G007082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7253f39169640fc3 : q11EdgeS000G007082P07AtanP3 = N3.frac (2086051541189221058181540851870212085794031664398060539629721) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanP3_exact : (q11EdgeS000G007082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G007082P07AtanP3 = N3.frac (2086051541189221058181540851870212085794031664398060539629721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7253f39169640fc3
  have hBridge2 : q11EdgeS000G007082P07AtanP2 = N3.frac (16326133986563152418541592769265842780881) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_091ea87bc530cdde
  have hBridge3 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge10 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16326133986563152418541592769265842780881 : Int) * (127773760947086285641 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2086051541189221058181540851870212085794031664398060539629721 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P07AtanP2 * (q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (2086051541189221058181540851870212085794031664398060539629721) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2086051541189221058181540851870212085794031664398060539629721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2086051541189221058181540851870212085794031664398060539629721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P07AtanP2 * (q11EdgeS000G007082P07AtanDown ^ 2)) = q11EdgeS000G007082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07AtanDown ^ 2) 2 q11EdgeS000G007082P07AtanP2 q11EdgeS000G007082P07AtanP3 q11EdgeS000G007082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e27f139642195f37 : q11EdgeS000G007082P07AtanP4 = N3.frac (266542650947212451875617129176275109467208163864775003057218674483124543379136161) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanP4_exact : (q11EdgeS000G007082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G007082P07AtanP4 = N3.frac (266542650947212451875617129176275109467208163864775003057218674483124543379136161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e27f139642195f37
  have hBridge2 : q11EdgeS000G007082P07AtanP3 = N3.frac (2086051541189221058181540851870212085794031664398060539629721) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7253f39169640fc3
  have hBridge3 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge10 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2086051541189221058181540851870212085794031664398060539629721 : Int) * (127773760947086285641 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (266542650947212451875617129176275109467208163864775003057218674483124543379136161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P07AtanP3 * (q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (266542650947212451875617129176275109467208163864775003057218674483124543379136161) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266542650947212451875617129176275109467208163864775003057218674483124543379136161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (266542650947212451875617129176275109467208163864775003057218674483124543379136161 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P07AtanP3 * (q11EdgeS000G007082P07AtanDown ^ 2)) = q11EdgeS000G007082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07AtanDown ^ 2) 3 q11EdgeS000G007082P07AtanP3 q11EdgeS000G007082P07AtanP4 q11EdgeS000G007082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d012fac3dd48a654 : q11EdgeS000G007082P07AtanP5 = N3.frac (34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanP5_exact : (q11EdgeS000G007082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G007082P07AtanP5 = N3.frac (34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d012fac3dd48a654
  have hBridge2 : q11EdgeS000G007082P07AtanP4 = N3.frac (266542650947212451875617129176275109467208163864775003057218674483124543379136161) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e27f139642195f37
  have hBridge3 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge10 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (266542650947212451875617129176275109467208163864775003057218674483124543379136161 : Int) * (127773760947086285641 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P07AtanP4 * (q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P07AtanP4 * (q11EdgeS000G007082P07AtanDown ^ 2)) = q11EdgeS000G007082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07AtanDown ^ 2) 4 q11EdgeS000G007082P07AtanP4 q11EdgeS000G007082P07AtanP5 q11EdgeS000G007082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_497e55380ba2c6cb : q11EdgeS000G007082P07AtanP6 = N3.frac (4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanP6_exact : (q11EdgeS000G007082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G007082P07AtanP6 = N3.frac (4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_497e55380ba2c6cb
  have hBridge2 : q11EdgeS000G007082P07AtanP5 = N3.frac (34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d012fac3dd48a654
  have hBridge3 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11303705629 : Int) * (11303705629 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (127773760947086285641 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082P07AtanDown ^ 2) = (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanDown) := pow_two q11EdgeS000G007082P07AtanDown
  have hBridge10 : (q11EdgeS000G007082P07AtanDown ^ 2) = N3.frac (127773760947086285641) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34057156964331785745467664325041064137230867164957288099473758224570533264359222167885605536678164201 : Int) * (127773760947086285641 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082P07AtanP5 * (q11EdgeS000G007082P07AtanDown ^ 2)) = N3.frac (4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082P07AtanP5 * (q11EdgeS000G007082P07AtanDown ^ 2)) = q11EdgeS000G007082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082P07AtanDown ^ 2) 5 q11EdgeS000G007082P07AtanP5 q11EdgeS000G007082P07AtanP6 q11EdgeS000G007082P07AtanP5_exact hBridge19
def q11EdgeS000G007082P07AtanSeries : QI := ⟨((1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Rat) / (45045 * 2 ^ 520)), ((1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G007082P07AtanShifted : QI := ⟨((1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Rat) / (45045 * 2 ^ 520)), ((1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G007082P07AtanPositive : QI := ⟨((4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G007082P07AtanValue : QI := ⟨((214475689845 : Rat) / 137438953472), ((857902759381 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_02d0bf27293b5e6b : q11EdgeS000G007082P07AtanSeries.lo = N3.frac (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f7ba7a6ea7b39ad : q11EdgeS000G007082P07AtanSeries.hi = N3.frac (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanSeries_exact : atser q11EdgeS000G007082P07AtanRatio = q11EdgeS000G007082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082P07AtanRatio q11EdgeS000G007082P07AtanDown q11EdgeS000G007082P07AtanUp q11EdgeS000G007082P07AtanH0 q11EdgeS000G007082P07AtanP6 q11EdgeS000G007082P07AtanSeries
    q11EdgeS000G007082P07AtanDown_exact q11EdgeS000G007082P07AtanUp_exact q11EdgeS000G007082P07AtanH0_exact q11EdgeS000G007082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P07AtanDown = N3.frac (11303705629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082P07AtanUp = N3.frac (5651852815) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G007082P07AtanH0 = N3.frac (8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_931045f480708e53
  have hBridge7 : q11EdgeS000G007082P07AtanP6 = N3.frac (4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_497e55380ba2c6cb
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (11303705629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11303705629 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11303705629 : Int) * (8947180621382820635109434776862587404636075807932299685549987128905949839867094109837783812486367103092422619680542113820493 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (101136295953604707376983872918229988205289310806595058806466319469891733816497320301246101158087228308986240873329870073764265419655097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanH0) = N3.frac (101136295953604707376983872918229988205289310806595058806466319469891733816497320301246101158087228308986240873329870073764265419655097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11303705629 : Int) * (4351611032497924441054312512455959375290090624255167222425882132227235224051632898826705520224872812181792682755786537841 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (49189330123265290435162311041773560605061920897313257664471738893347521109219518985109018684491268152868389719377595520115733206989 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanP6) = N3.frac (49189330123265290435162311041773560605061920897313257664471738893347521109219518985109018684491268152868389719377595520115733206989) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (49189330123265290435162311041773560605061920897313257664471738893347521109219518985109018684491268152868389719377595520115733206989 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (49189330123265290435162311041773560605061920897313257664471738893347521109219518985109018684491268152868389719377595520115733206989 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanP6) / (13 : Rat)) = N3.frac (49189330123265290435162311041773560605061920897313257664471738893347521109219518985109018684491268152868389719377595520115733206989) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((101136295953604707376983872918229988205289310806595058806466319469891733816497320301246101158087228308986240873329870073764265419655097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (49189330123265290435162311041773560605061920897313257664471738893347521109219518985109018684491268152868389719377595520115733206989 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanH0) - ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanP6) / (13 : Rat))) = N3.frac (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((101136295953604707376983872918229988205289310806595058806466319469891733816497320301246101158087228308986240873329870073764265419655097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (49189330123265290435162311041773560605061920897313257664471738893347521109219518985109018684491268152868389719377595520115733206989 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1589461633220490574776129755704530097269068918671077018520160775666417137631237889888350217173800247710477298130425866499065640502124666653140320103888627344821 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanH0) + ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanP6) / (13 : Rat))) = N3.frac (1589461633220490574776129755704530097269068918671077018520160775666417137631237889888350217173800247710477298130425866499065640502124666653140320103888627344821) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((5651852815 : Int) * 1099511627776 - (11303705629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G007082P07AtanUp - q11EdgeS000G007082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1589461633220490574776129755704530097269068918671077018520160775666417137631237889888350217173800247710477298130425866499065640502124666653140320103888627344821 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanH0) + ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P07AtanUp - q11EdgeS000G007082P07AtanDown)) = N3.frac (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082P07AtanSeries.lo = N3.frac (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02d0bf27293b5e6b
  have hBridge52 : q11EdgeS000G007082P07AtanSeries.hi = N3.frac (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f7ba7a6ea7b39ad
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanH0) - ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanP6) / (13 : Rat))) = q11EdgeS000G007082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanH0) + ((q11EdgeS000G007082P07AtanDown * q11EdgeS000G007082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G007082P07AtanUp - q11EdgeS000G007082P07AtanDown)) = q11EdgeS000G007082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c47650069031b20 : q11EdgeS000G007082P07AtanShifted.lo = N3.frac (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8200b16492a9ba55 : q11EdgeS000G007082P07AtanShifted.hi = N3.frac (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanShifted_exact : atanS q11EdgeS000G007082P07AtanReduced = q11EdgeS000G007082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082P07AtanReduced q11EdgeS000G007082P07AtanRatio q11EdgeS000G007082P07AtanIndex q11EdgeS000G007082P07AtanSeries q11EdgeS000G007082P07AtanShifted
    q11EdgeS000G007082P07AtanIndex_exact q11EdgeS000G007082P07AtanRatio_exact q11EdgeS000G007082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P07AtanSeries.lo = N3.frac (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02d0bf27293b5e6b
  have hBridge5 : q11EdgeS000G007082P07AtanSeries.hi = N3.frac (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f7ba7a6ea7b39ad
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082P07AtanSeries.lo) = N3.frac (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082P07AtanSeries.hi) = N3.frac (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082P07AtanShifted.lo = N3.frac (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c47650069031b20
  have hBridge17 : q11EdgeS000G007082P07AtanShifted.hi = N3.frac (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8200b16492a9ba55
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082P07AtanSeries.lo) = q11EdgeS000G007082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082P07AtanSeries.hi) = q11EdgeS000G007082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_9cb6737a764ebb69 : q11EdgeS000G007082P07AtanPositive.lo = N3.frac (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e1c2e055414f543 : q11EdgeS000G007082P07AtanPositive.hi = N3.frac (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G007082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082P07AtanPositive_exact : atanP q11EdgeS000G007082P07AtanMagnitude = q11EdgeS000G007082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082P07AtanMagnitude q11EdgeS000G007082P07AtanReduced q11EdgeS000G007082P07AtanShifted q11EdgeS000G007082P07AtanPositive
    q11EdgeS000G007082P07AtanReduced_exact q11EdgeS000G007082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P07AtanMagnitude = N3.frac (800848626351294050443) (8233252743750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8233252743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8233252743749999999 rfl
  have hInt7 : (1 : Int) * 8233252743750000000 < (800848626351294050443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792615373607544050442 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082P07AtanShifted.lo = N3.frac (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1c47650069031b20
  have hBridge24 : q11EdgeS000G007082P07AtanShifted.hi = N3.frac (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8200b16492a9ba55
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1589461633361109738225113625767114144485102094913522621856504401156867862877562759863486559532119436122972293971320270611429401830450120717613860915510468322741 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P07AtanShifted.hi) = N3.frac (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (1589461633220490574776129414822472343040606202996261499029385782587305319250362275099199686275478960819210731324926382974577341124183911366403365701857502911051 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P07AtanShifted.lo) = N3.frac (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082P07AtanPositive.lo = N3.frac (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cb6737a764ebb69
  have hBridge46 : q11EdgeS000G007082P07AtanPositive.hi = N3.frac (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e1c2e055414f543
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082P07AtanShifted.hi) = q11EdgeS000G007082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082P07AtanShifted.lo) = q11EdgeS000G007082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082P07AtanValue_exact : atanI q11EdgeS000G007082P07AtanArgument = q11EdgeS000G007082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082P07AtanArgument q11EdgeS000G007082P07AtanMagnitude q11EdgeS000G007082P07AtanPositive q11EdgeS000G007082P07AtanValue
    q11EdgeS000G007082P07AtanMagnitude_exact q11EdgeS000G007082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P07AtanArgument = N3.frac (800848626351294050443) (8233252743750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8233252743750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8233252743749999999 rfl
  have hInt7 : (0 : Int) * 8233252743750000000 ≤ (800848626351294050443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800848626351294050443 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082P07AtanPositive.lo = N3.frac (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9cb6737a764ebb69
  have hBridge10 : q11EdgeS000G007082P07AtanPositive.hi = N3.frac (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e1c2e055414f543
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1715805518760 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1674168659686973116569430308052142433345040663580182075620655137719147333396200776968053014650654673779754676713806695225436247205542176085134018610146719680112748749737951232 rfl
  have hInt13 : (4601958020959107028011479223128485992035813662111307441745393524333454021220897950000643336155346896335639268894270473339683069161769681854598590605678004615387867582903811807 : Int) * 1099511627776 < ((1715805518760 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1274828938966661094125452289819841642886932155700014993224842055798659603784770529526285011525752381397479137016712172746767579216645974516609651895122118719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G007082P07AtanPositive.lo) = N3.frac (1715805518760) 1099511627776 := root129_rdn_cert (1715805518760 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1715805518762 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1674168675899266015400184627105489410670952053514200193991896998171930687923184824420589538598284321316604298262738548954864253182445257623997043654754035385878453218101428223 rfl
  have hInt17 : (4601958020961789125717740786190125779480365038371183969846492021749129194485260943261252368881577689668185756896673388125244303475216477270036592144665565955014818662480937249 : Int) * 1099511627776 ≤ (1715805518762 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1274828922754368195294697970766494665561020765765996874853600195345876249257786482073748487578122733860629515467780319017339573239742892977746626850514803014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G007082P07AtanPositive.hi) = N3.frac (1715805518762) 1099511627776 := root129_rup_cert (1715805518762 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082P07AtanValue.lo = N3.frac (214475689845) (137438953472) := rfl
  have hBridge20 : q11EdgeS000G007082P07AtanValue.hi = N3.frac (857902759381) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1715805518760 : Int) * 137438953472 = (214475689845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082P07AtanPositive.lo) = q11EdgeS000G007082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1715805518762 : Int) * 549755813888 = (857902759381 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082P07AtanPositive.hi) = q11EdgeS000G007082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082P07 : EV := ⟨⟨((-518458039037 : Rat) / 549755813888), ((-1036916078071 : Rat) / 1099511627776)⟩, ⟨((272612969317 : Rat) / 1099511627776), ((545225938637 : Rat) / 2199023255552)⟩, ⟨((214475689845 : Rat) / 137438953472), ((857902759381 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS000G007082P07AtU_exact : edge q11EdgeS000G007082P07U q11EdgeS000G007082Y = q11EdgeS000G007082P07 := by
  refine q11Edge082_exact q11EdgeS000G007082P07U q11EdgeS000G007082Y q11EdgeS000G007082P07LogArgument q11EdgeS000G007082P07AtanArgument q11EdgeS000G007082P07LogValue q11EdgeS000G007082P07AtanValue q11EdgeS000G007082P07
    q11EdgeS000G007082P07LogArgument_exact q11EdgeS000G007082P07AtanArgument_exact q11EdgeS000G007082P07LogValue_exact q11EdgeS000G007082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082P07U = N3.frac (800848626351294050443) (625020681970440675625) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (625020681970440675625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625020681970440675624 rfl
  have hInt18 : (0 : Int) * 625020681970440675625 ≤ (800848626351294050443 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800848626351294050443 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082P07LogValue.lo = N3.frac (272612969317) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G007082P07LogValue.hi = N3.frac (545225938637) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (272612969317 : Int) * (1099511627776 : Int) = (272612969317 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.lo) = N3.frac (272612969317) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (545225938637 : Int) * (2199023255552 : Int) = (545225938637 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.hi) = N3.frac (545225938637) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082P07AtanValue.lo = N3.frac (214475689845) (137438953472) := rfl
  have hBridge37 : q11EdgeS000G007082P07AtanValue.hi = N3.frac (857902759381) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((272612969317 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826898658459 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.lo) - (1 : Rat)) = N3.frac (-826898658459) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625020681970440675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687217507426984842372484956160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800848626351294050443 : Int) * (-826898658459 : Int) * (687217507426984842372484956160000 : Int) = (-662220654758618006369944974647337 : Int) * 625020681970440675625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.lo) - (1 : Rat))) = N3.frac (-662220654758618006369944974647337) (687217507426984842372484956160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073777355354663816207007744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (214475689845 : Int) * (1073777355354663816207007744 : Int) = (22072907023550253277734375 : Int) * 1000033091152705081 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082P07AtanValue.lo) = N3.frac (22072907023550253277734375) (1073777355354663816207007744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687217507426984842372484956160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073777355354663816207007744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687217507426984842372484956160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-662220654758618006369944974647337 : Int) * 1073777355354663816207007744 + (22072907023550253277734375 : Int) * 687217507426984842372484956160000) * (687217507426984842372484956160000 : Int) = (-648093994263545844272194974647337 : Int) * 687217507426984842372484956160000 * 1073777355354663816207007744 := rfl
  have hBridge57 : ((q11EdgeS000G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P07AtanValue.lo)) = N3.frac (-648093994263545844272194974647337) (687217507426984842372484956160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((545225938637 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1653797316915 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1653797316915) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625020681970440675625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (274887002970793936948993982464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800848626351294050443 : Int) * (-1653797316915 : Int) * (274887002970793936948993982464000 : Int) = (-264888261902966693372167213428669 : Int) * 625020681970440675625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.hi) - (1 : Rat))) = N3.frac (-264888261902966693372167213428669) (274887002970793936948993982464000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (857902759381 : Int) * (4295109421418655264828030976 : Int) = (88291628094303928770234375 : Int) * 1000033091152705081 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082P07AtanValue.hi) = N3.frac (88291628094303928770234375) (4295109421418655264828030976) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (274887002970793936948993982464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4295109421418655264828030976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (274887002970793936948993982464000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-264888261902966693372167213428669 : Int) * 4295109421418655264828030976 + (88291628094303928770234375 : Int) * 274887002970793936948993982464000) * (274887002970793936948993982464000 : Int) = (-259237597704931241930872213428669 : Int) * 274887002970793936948993982464000 * 4295109421418655264828030976 := rfl
  have hBridge77 : ((q11EdgeS000G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P07AtanValue.hi)) = N3.frac (-259237597704931241930872213428669) (274887002970793936948993982464000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687217507426984842372484956160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1036916078074 : Int) * 687217507426984842372484956160000 ≤ (-648093994263545844272194974647337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 418192094600891600052470822207488 rfl
  have hInt80 : (-648093994263545844272194974647337 : Int) * 1099511627776 < ((-1036916078074 : Int)+1) * 687217507426984842372484956160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 269025412826093242320014133952511 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P07AtanValue.lo))) = N3.frac (-1036916078074) 1099511627776 := root129_rdn_cert (-1036916078074 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (274887002970793936948993982464000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1036916078071 : Int)-1) * 274887002970793936948993982464000 < (-259237597704931241930872213428669 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153070303656717148095284674297855 rfl
  have hInt84 : (-259237597704931241930872213428669 : Int) * 1099511627776 ≤ (-1036916078071 : Int) * 274887002970793936948993982464000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121816699314076788853709308166144 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P07AtanValue.hi))) = N3.frac (-1036916078071) 1099511627776 := root129_rup_cert (-1036916078071 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082P07.g.lo = N3.frac (-518458039037) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1036916078074 : Int) * 549755813888 = (-518458039037 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P07AtanValue.lo))) = q11EdgeS000G007082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082P07.g.hi = N3.frac (-1036916078071) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1036916078071 : Int) * 1099511627776 = (-1036916078071 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082P07AtanValue.hi))) = q11EdgeS000G007082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082P07.l.lo = N3.frac (272612969317) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (272612969317 : Int) * 1099511627776 = (272612969317 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.lo) = q11EdgeS000G007082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082P07.l.hi = N3.frac (545225938637) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (545225938637 : Int) * 2199023255552 = (545225938637 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082P07LogValue.hi) = q11EdgeS000G007082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082P07.a.lo = N3.frac (214475689845) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (214475689845 : Int) * 137438953472 = (214475689845 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS000G007082P07AtanValue.lo = q11EdgeS000G007082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082P07.a.hi = N3.frac (857902759381) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (857902759381 : Int) * 549755813888 = (857902759381 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS000G007082P07AtanValue.hi = q11EdgeS000G007082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082P07_exact : edge (q11EdgeS000G007082X - pinnedEdge 7) q11EdgeS000G007082Y = q11EdgeS000G007082P07 := by
  rw [q11EdgeS000G007082P07U_exact]
  exact q11EdgeS000G007082P07AtU_exact

end Li2Lean.P0.Q11Data
end
