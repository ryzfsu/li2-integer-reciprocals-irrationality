/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082F00U : Rat := ((581484953343453392061 : Rat) / 200585915790318445000)
def q11EdgeS001G030082F00LogArgument : Rat := ((338739271164039959683422548784206977827721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082F00AtanArgument : Rat := ((581484953343453392061 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082F00U_exact : q11EdgeS001G030082X + frequencyEdge 0 = q11EdgeS001G030082F00U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 2 + (1 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (581484953343453392061 : Int) * 200585915790318445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G030082X + frequencyEdge 0) = N3.frac (581484953343453392061) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082F00U = N3.frac (581484953343453392061) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (581484953343453392061 : Int) * 200585915790318445000 = (581484953343453392061 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X + frequencyEdge 0) = q11EdgeS001G030082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082F00LogArgument_exact : q11EdgeS001G030082F00U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082F00LogArgument := by
  have hBridge1 : q11EdgeS001G030082F00U = N3.frac (581484953343453392061) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (581484953343453392061 : Int) * (581484953343453392061 : Int) * (40234709613440722488007594507218025000000 : Int) = (338124750964838168198522548784206977827721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082F00U * q11EdgeS001G030082F00U) = N3.frac (338124750964838168198522548784206977827721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00U ^ 2) = (q11EdgeS001G030082F00U * q11EdgeS001G030082F00U) := pow_two q11EdgeS001G030082F00U
  have hBridge8 : (q11EdgeS001G030082F00U ^ 2) = N3.frac (338124750964838168198522548784206977827721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((338124750964838168198522548784206977827721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (338739271164039959683422548784206977827721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082F00U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (338739271164039959683422548784206977827721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082F00LogArgument = N3.frac (338739271164039959683422548784206977827721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (338739271164039959683422548784206977827721 : Int) * 40234709613440722488007594507218025000000 = (338739271164039959683422548784206977827721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082F00U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082F00AtanArgument_exact : q11EdgeS001G030082F00U / q11EdgeS001G030082Y = q11EdgeS001G030082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G030082F00U = N3.frac (581484953343453392061) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (581484953343453392061 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (581484953343453392061 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082F00U / q11EdgeS001G030082Y) = N3.frac (581484953343453392061) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082F00AtanArgument = N3.frac (581484953343453392061) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (581484953343453392061 : Int) * 24789517930000000000 = (581484953343453392061 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082F00U / q11EdgeS001G030082Y) = q11EdgeS001G030082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082F00LogK : Int := 3
def q11EdgeS001G030082F00LogDown : Rat := ((1157109654225 : Rat) / 1099511627776)
def q11EdgeS001G030082F00LogUp : Rat := ((578554827113 : Rat) / 549755813888)
def q11EdgeS001G030082F00LogY : Rat := ((57598026449 : Rat) / 2256621282001)
theorem q11EdgeS001G030082F00LogK_exact : logRed q11EdgeS001G030082F00LogArgument = q11EdgeS001G030082F00LogK := by
  have hBridge1 : q11EdgeS001G030082F00LogArgument = N3.frac (338739271164039959683422548784206977827721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12985539242599414937387005332412692282681 : Int) * 338739271164039959683422548784206977827721 + (-109326304103378958665267754573733841002970 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082F00LogArgument.num = (338739271164039959683422548784206977827721 : Int) ∧ q11EdgeS001G030082F00LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (12985539242599414937387005332412692282681) (-109326304103378958665267754573733841002970) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 338739271164039959683422548784206977827721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (338739271164039959683422548784206977827721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 338739271164039959683422548784206977827721 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (321877676907525779904060756057744200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (338739271164039959683422548784206977827721 : Int) * 1 * (321877676907525779904060756057744200000000 : Int) = (338739271164039959683422548784206977827721 : Int) * 40234709613440722488007594507218025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082F00LogArgument / pow2z (3 : Int)) = N3.frac (338739271164039959683422548784206977827721) (321877676907525779904060756057744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (321877676907525779904060756057744200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321877676907525779904060756057744199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (338739271164039959683422548784206977827721 : Int) * 3 ≤ (4 : Int) * 321877676907525779904060756057744200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 271292894137983240565975377878355866516837 rfl
  have hBridge42 : (q11EdgeS001G030082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (321877676907525779904060756057744200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321877676907525779904060756057744199999999 rfl
  have hInt45 : (2 : Int) * 321877676907525779904060756057744200000000 ≤ (338739271164039959683422548784206977827721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 372462459677068319242146134237132533483163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G030082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 338739271164039959683422548784206977827721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G030082F00LogDown_exact : rdn (q11EdgeS001G030082F00LogArgument / pow2z q11EdgeS001G030082F00LogK) = q11EdgeS001G030082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogArgument = N3.frac (338739271164039959683422548784206977827721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321877676907525779904060756057744200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338739271164039959683422548784206977827721 : Int) * 1 * (321877676907525779904060756057744200000000 : Int) = (338739271164039959683422548784206977827721 : Int) * 40234709613440722488007594507218025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F00LogArgument / pow2z q11EdgeS001G030082F00LogK) = N3.frac (338739271164039959683422548784206977827721) (321877676907525779904060756057744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (321877676907525779904060756057744200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1157109654225 : Int) * 321877676907525779904060756057744200000000 ≤ (338739271164039959683422548784206977827721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16011902768145141177718557155812206378496 rfl
  have hInt18 : (338739271164039959683422548784206977827721 : Int) * 1099511627776 < ((1157109654225 : Int)+1) * 321877676907525779904060756057744200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305865774139380638726342198901931993621503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082F00LogArgument / pow2z q11EdgeS001G030082F00LogK)) = N3.frac (1157109654225) 1099511627776 := root129_rdn_cert (1157109654225 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F00LogDown = N3.frac (1157109654225) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157109654225 : Int) * 1099511627776 = (1157109654225 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082F00LogArgument / pow2z q11EdgeS001G030082F00LogK)) = q11EdgeS001G030082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F00LogUp_exact : rup (q11EdgeS001G030082F00LogArgument / pow2z q11EdgeS001G030082F00LogK) = q11EdgeS001G030082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G030082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogArgument = N3.frac (338739271164039959683422548784206977827721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321877676907525779904060756057744200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (338739271164039959683422548784206977827721 : Int) * 1 * (321877676907525779904060756057744200000000 : Int) = (338739271164039959683422548784206977827721 : Int) * 40234709613440722488007594507218025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F00LogArgument / pow2z q11EdgeS001G030082F00LogK) = N3.frac (338739271164039959683422548784206977827721) (321877676907525779904060756057744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (321877676907525779904060756057744200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1157109654226 : Int)-1) * 321877676907525779904060756057744200000000 < (338739271164039959683422548784206977827721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16011902768145141177718557155812206378495 rfl
  have hInt18 : (338739271164039959683422548784206977827721 : Int) * 1099511627776 ≤ (1157109654226 : Int) * 321877676907525779904060756057744200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 305865774139380638726342198901931993621504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082F00LogArgument / pow2z q11EdgeS001G030082F00LogK)) = N3.frac (1157109654226) 1099511627776 := root129_rup_cert (1157109654226 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F00LogUp = N3.frac (578554827113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1157109654226 : Int) * 549755813888 = (578554827113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082F00LogArgument / pow2z q11EdgeS001G030082F00LogK)) = q11EdgeS001G030082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F00LogY_exact : logCoordinate q11EdgeS001G030082F00LogDown = q11EdgeS001G030082F00LogY := by
  have hBridge1 : q11EdgeS001G030082F00LogDown = N3.frac (1157109654225) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1157109654225 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (57598026449 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082F00LogDown - (1 : Rat)) = N3.frac (57598026449) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1157109654225 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2256621282001 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082F00LogDown + (1 : Rat)) = N3.frac (2256621282001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57598026449 : Int) * 1099511627776 * (2256621282001 : Int) = (57598026449 : Int) * 1099511627776 * (2256621282001 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082F00LogDown - (1 : Rat)) / (q11EdgeS001G030082F00LogDown + (1 : Rat))) = N3.frac (57598026449) (2256621282001) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082F00LogDown = ((q11EdgeS001G030082F00LogDown - (1 : Rat)) / (q11EdgeS001G030082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082F00LogDown = N3.frac (57598026449) (2256621282001) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt23 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57598026449 : Int) * 2256621282001 = (57598026449 : Int) * 2256621282001 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082F00LogDown = q11EdgeS001G030082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082F00LogH0 : Rat := ((11868186777037197768059379259227186436097805691407145765621787584180294688403043538848038913361343008751935680148344245840016108 : Rat) / 11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465)
def q11EdgeS001G030082F00LogH1 : Rat := ((777000371152153498244812498992922415299964102171636866986880349470085530350574316559069876362575999843 : Rat) / 2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465)
def q11EdgeS001G030082F00LogH2 : Rat := ((91556137362767748774676433509921012691364103944021681202393808555292857473888 : Rat) / 457567654616304690830620726314766485902640027554356102526071169277716352783465)
def q11EdgeS001G030082F00LogH3 : Rat := ((2568561879641685642595120543666957796570111948549039 : Rat) / 17970822436258323132427528893517159663911462985704693)
def q11EdgeS001G030082F00LogH4 : Rat := ((56045593508035581764150420 : Rat) / 504141621427603839889836099)
def q11EdgeS001G030082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F00LogP1 : Rat := ((3317532650819703549601 : Rat) / 5092339610379836766564001)
def q11EdgeS001G030082F00LogP2 : Rat := ((11006022889254809078916337854528479067259201 : Rat) / 25931922707443467723560647753993015388039629128001)
def q11EdgeS001G030082F00LogP3 : Rat := ((36512840290771839318133398174576463130342704393988842682027128801 : Rat) / 132054157176422710196427338041779649611151523103710274899299038752587692001)
def q11EdgeS001G030082F00LogP4 : Rat := ((121132539838800775430821371152693378325761748219086468052685081936720463094358119158401 : Rat) / 672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001)
def q11EdgeS001G030082F00LogP5 : Rat := ((401861155991940082215117255084543965987349563023094014455377097573327418181202382363923709763465422479348001 : Rat) / 3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001)
def q11EdgeS001G030082F00LogP6 : Rat := ((1333187506099411375605690272859592502378746116564523746447311909248358890658199927813809585487286222480357650942681304535843697601 : Rat) / 17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001)
theorem q11EdgeS001G030082F00LogH6_exact : hsum (q11EdgeS001G030082F00LogY ^ 2) 6 0 = q11EdgeS001G030082F00LogH6 := by
  have hBridge1 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt2 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge6 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge8 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082F00LogH5_exact : hsum (q11EdgeS001G030082F00LogY ^ 2) 5 1 = q11EdgeS001G030082F00LogH5 := by
  have hBridge1 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt2 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge6 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge8 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3317532650819703549601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5092339610379836766564001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH6)) = q11EdgeS001G030082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 5 0 q11EdgeS001G030082F00LogH6 q11EdgeS001G030082F00LogH5 q11EdgeS001G030082F00LogH6_exact hBridge32
theorem q11EdgeS001G030082F00LogH4_exact : hsum (q11EdgeS001G030082F00LogY ^ 2) 4 2 = q11EdgeS001G030082F00LogH4 := by
  have hBridge1 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt2 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge6 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge8 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogH4 = N3.frac (56045593508035581764150420) (504141621427603839889836099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56015735714178204432204011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3317532650819703549601 : Int) * (1 : Int) * (56015735714178204432204011 : Int) = (3317532650819703549601 : Int) * 5092339610379836766564001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH5) = N3.frac (3317532650819703549601) (56015735714178204432204011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56015735714178204432204011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (504141621427603839889836099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56015735714178204432204011 + (3317532650819703549601 : Int) * 9) * (504141621427603839889836099 : Int) = (56045593508035581764150420 : Int) * 9 * 56015735714178204432204011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH5)) = N3.frac (56045593508035581764150420) (504141621427603839889836099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (504141621427603839889836099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (504141621427603839889836099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56045593508035581764150420 : Int) * 504141621427603839889836099 = (56045593508035581764150420 : Int) * 504141621427603839889836099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH5)) = q11EdgeS001G030082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 4 1 q11EdgeS001G030082F00LogH5 q11EdgeS001G030082F00LogH4 q11EdgeS001G030082F00LogH5_exact hBridge32
theorem q11EdgeS001G030082F00LogH3_exact : hsum (q11EdgeS001G030082F00LogY ^ 2) 3 3 = q11EdgeS001G030082F00LogH3 := by
  have hBridge1 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt2 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge6 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge8 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogH3 = N3.frac (2568561879641685642595120543666957796570111948549039) (17970822436258323132427528893517159663911462985704693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F00LogH4 = N3.frac (56045593508035581764150420) (504141621427603839889836099) := rfl
  have hInt19 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (504141621427603839889836099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2567260348036903304632504127645308523415923283672099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3317532650819703549601 : Int) * (56045593508035581764150420 : Int) * (2567260348036903304632504127645308523415923283672099 : Int) = (185933086397476851802345145949896164884094982420 : Int) * 5092339610379836766564001 * 504141621427603839889836099 := rfl
  have hBridge23 : ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH4) = N3.frac (185933086397476851802345145949896164884094982420) (2567260348036903304632504127645308523415923283672099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2567260348036903304632504127645308523415923283672099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17970822436258323132427528893517159663911462985704693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2567260348036903304632504127645308523415923283672099 + (185933086397476851802345145949896164884094982420 : Int) * 7) * (17970822436258323132427528893517159663911462985704693 : Int) = (2568561879641685642595120543666957796570111948549039 : Int) * 7 * 2567260348036903304632504127645308523415923283672099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH4)) = N3.frac (2568561879641685642595120543666957796570111948549039) (17970822436258323132427528893517159663911462985704693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17970822436258323132427528893517159663911462985704693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17970822436258323132427528893517159663911462985704693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2568561879641685642595120543666957796570111948549039 : Int) * 17970822436258323132427528893517159663911462985704693 = (2568561879641685642595120543666957796570111948549039 : Int) * 17970822436258323132427528893517159663911462985704693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH4)) = q11EdgeS001G030082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 3 2 q11EdgeS001G030082F00LogH4 q11EdgeS001G030082F00LogH3 q11EdgeS001G030082F00LogH4_exact hBridge32
theorem q11EdgeS001G030082F00LogH2_exact : hsum (q11EdgeS001G030082F00LogY ^ 2) 2 4 = q11EdgeS001G030082F00LogH2 := by
  have hBridge1 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt2 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge6 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge8 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogH2 = N3.frac (91556137362767748774676433509921012691364103944021681202393808555292857473888) (457567654616304690830620726314766485902640027554356102526071169277716352783465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F00LogH3 = N3.frac (2568561879641685642595120543666957796570111948549039) (17970822436258323132427528893517159663911462985704693) := rfl
  have hInt19 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17970822436258323132427528893517159663911462985704693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91513530923260938166124145262953297180528005510871220505214233855543270556693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3317532650819703549601 : Int) * (2568561879641685642595120543666957796570111948549039 : Int) * (91513530923260938166124145262953297180528005510871220505214233855543270556693 : Int) = (8521287901362121710457649393543102167219686630092139435914939949917383439 : Int) * 5092339610379836766564001 * 17970822436258323132427528893517159663911462985704693 := rfl
  have hBridge23 : ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH3) = N3.frac (8521287901362121710457649393543102167219686630092139435914939949917383439) (91513530923260938166124145262953297180528005510871220505214233855543270556693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91513530923260938166124145262953297180528005510871220505214233855543270556693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (457567654616304690830620726314766485902640027554356102526071169277716352783465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 91513530923260938166124145262953297180528005510871220505214233855543270556693 + (8521287901362121710457649393543102167219686630092139435914939949917383439 : Int) * 5) * (457567654616304690830620726314766485902640027554356102526071169277716352783465 : Int) = (91556137362767748774676433509921012691364103944021681202393808555292857473888 : Int) * 5 * 91513530923260938166124145262953297180528005510871220505214233855543270556693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH3)) = N3.frac (91556137362767748774676433509921012691364103944021681202393808555292857473888) (457567654616304690830620726314766485902640027554356102526071169277716352783465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (457567654616304690830620726314766485902640027554356102526071169277716352783465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (457567654616304690830620726314766485902640027554356102526071169277716352783465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91556137362767748774676433509921012691364103944021681202393808555292857473888 : Int) * 457567654616304690830620726314766485902640027554356102526071169277716352783465 = (91556137362767748774676433509921012691364103944021681202393808555292857473888 : Int) * 457567654616304690830620726314766485902640027554356102526071169277716352783465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH3)) = q11EdgeS001G030082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 2 3 q11EdgeS001G030082F00LogH3 q11EdgeS001G030082F00LogH2 q11EdgeS001G030082F00LogH3_exact hBridge32
theorem q11EdgeS001G030082F00LogH1_exact : hsum (q11EdgeS001G030082F00LogY ^ 2) 1 5 = q11EdgeS001G030082F00LogH1 := by
  have hBridge1 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt2 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge6 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge8 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogH1 = N3.frac (777000371152153498244812498992922415299964102171636866986880349470085530350574316559069876362575999843) (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F00LogH2 = N3.frac (91556137362767748774676433509921012691364103944021681202393808555292857473888) (457567654616304690830620726314766485902640027554356102526071169277716352783465) := rfl
  have hInt19 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (457567654616304690830620726314766485902640027554356102526071169277716352783465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3317532650819703549601 : Int) * (91556137362767748774676433509921012691364103944021681202393808555292857473888 : Int) * (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 : Int) = (303740475083915791711004024043083149412990105224533425978462013924939207552458759390628175770318688 : Int) * 5092339610379836766564001 * 457567654616304690830620726314766485902640027554356102526071169277716352783465 := rfl
  have hBridge23 : ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH2) = N3.frac (303740475083915791711004024043083149412990105224533425978462013924939207552458759390628175770318688) (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 + (303740475083915791711004024043083149412990105224533425978462013924939207552458759390628175770318688 : Int) * 3) * (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 : Int) = (777000371152153498244812498992922415299964102171636866986880349470085530350574316559069876362575999843 : Int) * 3 * 2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH2)) = N3.frac (777000371152153498244812498992922415299964102171636866986880349470085530350574316559069876362575999843) (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (777000371152153498244812498992922415299964102171636866986880349470085530350574316559069876362575999843 : Int) * 2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 = (777000371152153498244812498992922415299964102171636866986880349470085530350574316559069876362575999843 : Int) * 2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH2)) = q11EdgeS001G030082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 1 4 q11EdgeS001G030082F00LogH2 q11EdgeS001G030082F00LogH1 q11EdgeS001G030082F00LogH2_exact hBridge32
theorem q11EdgeS001G030082F00LogH0_exact : hsum (q11EdgeS001G030082F00LogY ^ 2) 0 6 = q11EdgeS001G030082F00LogH0 := by
  have hBridge1 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt2 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge6 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge8 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F00LogH0 = N3.frac (11868186777037197768059379259227186436097805691407145765621787584180294688403043538848038913361343008751935680148344245840016108) (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F00LogH1 = N3.frac (777000371152153498244812498992922415299964102171636866986880349470085530350574316559069876362575999843) (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465) := rfl
  have hInt19 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3317532650819703549601 : Int) * (777000371152153498244812498992922415299964102171636866986880349470085530350574316559069876362575999843 : Int) * (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 : Int) = (2577724100996297310513597823103594560383680194380120055890650453423959461188700710029584353676723327630943127497438718712643 : Int) * 5092339610379836766564001 * 2330089892031208747359304484906637996451653336199237000682705662368481773429065573399037744560417043465 := rfl
  have hBridge23 : ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH1) = N3.frac (2577724100996297310513597823103594560383680194380120055890650453423959461188700710029584353676723327630943127497438718712643) (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 + (2577724100996297310513597823103594560383680194380120055890650453423959461188700710029584353676723327630943127497438718712643 : Int) * 1) * (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 : Int) = (11868186777037197768059379259227186436097805691407145765621787584180294688403043538848038913361343008751935680148344245840016108 : Int) * 1 * 11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH1)) = N3.frac (11868186777037197768059379259227186436097805691407145765621787584180294688403043538848038913361343008751935680148344245840016108) (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11868186777037197768059379259227186436097805691407145765621787584180294688403043538848038913361343008751935680148344245840016108 : Int) * 11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 = (11868186777037197768059379259227186436097805691407145765621787584180294688403043538848038913361343008751935680148344245840016108 : Int) * 11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F00LogY ^ 2) * q11EdgeS001G030082F00LogH1)) = q11EdgeS001G030082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 0 5 q11EdgeS001G030082F00LogH1 q11EdgeS001G030082F00LogH0 q11EdgeS001G030082F00LogH1_exact hBridge32
theorem q11EdgeS001G030082F00LogP0_exact : (q11EdgeS001G030082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F00LogP0 := by
  have hBridge1 : q11EdgeS001G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082F00LogP1_exact : (q11EdgeS001G030082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F00LogP1 := by
  have hBridge1 : q11EdgeS001G030082F00LogP1 = N3.frac (3317532650819703549601) (5092339610379836766564001) := rfl
  have hBridge2 : q11EdgeS001G030082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt4 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge8 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge10 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3317532650819703549601 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 1 * 5092339610379836766564001 := rfl
  have hBridge15 : (q11EdgeS001G030082F00LogP0 * (q11EdgeS001G030082F00LogY ^ 2)) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3317532650819703549601 : Int) * 5092339610379836766564001 = (3317532650819703549601 : Int) * 5092339610379836766564001 := rfl
  have hBridge19 : (q11EdgeS001G030082F00LogP0 * (q11EdgeS001G030082F00LogY ^ 2)) = q11EdgeS001G030082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 0 q11EdgeS001G030082F00LogP0 q11EdgeS001G030082F00LogP1 q11EdgeS001G030082F00LogP0_exact hBridge19
theorem q11EdgeS001G030082F00LogP2_exact : (q11EdgeS001G030082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F00LogP2 := by
  have hBridge1 : q11EdgeS001G030082F00LogP2 = N3.frac (11006022889254809078916337854528479067259201) (25931922707443467723560647753993015388039629128001) := rfl
  have hBridge2 : q11EdgeS001G030082F00LogP1 = N3.frac (3317532650819703549601) (5092339610379836766564001) := rfl
  have hBridge3 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt4 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge8 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge10 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge9.trans hBridge8
  have hInt11 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (25931922707443467723560647753993015388039629128001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3317532650819703549601 : Int) * (3317532650819703549601 : Int) * (25931922707443467723560647753993015388039629128001 : Int) = (11006022889254809078916337854528479067259201 : Int) * 5092339610379836766564001 * 5092339610379836766564001 := rfl
  have hBridge15 : (q11EdgeS001G030082F00LogP1 * (q11EdgeS001G030082F00LogY ^ 2)) = N3.frac (11006022889254809078916337854528479067259201) (25931922707443467723560647753993015388039629128001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25931922707443467723560647753993015388039629128001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (25931922707443467723560647753993015388039629128001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11006022889254809078916337854528479067259201 : Int) * 25931922707443467723560647753993015388039629128001 = (11006022889254809078916337854528479067259201 : Int) * 25931922707443467723560647753993015388039629128001 := rfl
  have hBridge19 : (q11EdgeS001G030082F00LogP1 * (q11EdgeS001G030082F00LogY ^ 2)) = q11EdgeS001G030082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 1 q11EdgeS001G030082F00LogP1 q11EdgeS001G030082F00LogP2 q11EdgeS001G030082F00LogP1_exact hBridge19
theorem q11EdgeS001G030082F00LogP3_exact : (q11EdgeS001G030082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F00LogP3 := by
  have hBridge1 : q11EdgeS001G030082F00LogP3 = N3.frac (36512840290771839318133398174576463130342704393988842682027128801) (132054157176422710196427338041779649611151523103710274899299038752587692001) := rfl
  have hBridge2 : q11EdgeS001G030082F00LogP2 = N3.frac (11006022889254809078916337854528479067259201) (25931922707443467723560647753993015388039629128001) := rfl
  have hBridge3 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt4 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge8 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge10 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge9.trans hBridge8
  have hInt11 : (25931922707443467723560647753993015388039629128001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132054157176422710196427338041779649611151523103710274899299038752587692001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11006022889254809078916337854528479067259201 : Int) * (3317532650819703549601 : Int) * (132054157176422710196427338041779649611151523103710274899299038752587692001 : Int) = (36512840290771839318133398174576463130342704393988842682027128801 : Int) * 25931922707443467723560647753993015388039629128001 * 5092339610379836766564001 := rfl
  have hBridge15 : (q11EdgeS001G030082F00LogP2 * (q11EdgeS001G030082F00LogY ^ 2)) = N3.frac (36512840290771839318133398174576463130342704393988842682027128801) (132054157176422710196427338041779649611151523103710274899299038752587692001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132054157176422710196427338041779649611151523103710274899299038752587692001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132054157176422710196427338041779649611151523103710274899299038752587692001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36512840290771839318133398174576463130342704393988842682027128801 : Int) * 132054157176422710196427338041779649611151523103710274899299038752587692001 = (36512840290771839318133398174576463130342704393988842682027128801 : Int) * 132054157176422710196427338041779649611151523103710274899299038752587692001 := rfl
  have hBridge19 : (q11EdgeS001G030082F00LogP2 * (q11EdgeS001G030082F00LogY ^ 2)) = q11EdgeS001G030082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 2 q11EdgeS001G030082F00LogP2 q11EdgeS001G030082F00LogP3 q11EdgeS001G030082F00LogP2_exact hBridge19
theorem q11EdgeS001G030082F00LogP4_exact : (q11EdgeS001G030082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F00LogP4 := by
  have hBridge1 : q11EdgeS001G030082F00LogP4 = N3.frac (121132539838800775430821371152693378325761748219086468052685081936720463094358119158401) (672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001) := rfl
  have hBridge2 : q11EdgeS001G030082F00LogP3 = N3.frac (36512840290771839318133398174576463130342704393988842682027128801) (132054157176422710196427338041779649611151523103710274899299038752587692001) := rfl
  have hBridge3 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt4 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge8 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge10 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge9.trans hBridge8
  have hInt11 : (132054157176422710196427338041779649611151523103710274899299038752587692001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36512840290771839318133398174576463130342704393988842682027128801 : Int) * (3317532650819703549601 : Int) * (672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001 : Int) = (121132539838800775430821371152693378325761748219086468052685081936720463094358119158401 : Int) * 132054157176422710196427338041779649611151523103710274899299038752587692001 * 5092339610379836766564001 := rfl
  have hBridge15 : (q11EdgeS001G030082F00LogP3 * (q11EdgeS001G030082F00LogY ^ 2)) = N3.frac (121132539838800775430821371152693378325761748219086468052685081936720463094358119158401) (672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (121132539838800775430821371152693378325761748219086468052685081936720463094358119158401 : Int) * 672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001 = (121132539838800775430821371152693378325761748219086468052685081936720463094358119158401 : Int) * 672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001 := rfl
  have hBridge19 : (q11EdgeS001G030082F00LogP3 * (q11EdgeS001G030082F00LogY ^ 2)) = q11EdgeS001G030082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 3 q11EdgeS001G030082F00LogP3 q11EdgeS001G030082F00LogP4 q11EdgeS001G030082F00LogP3_exact hBridge19
theorem q11EdgeS001G030082F00LogP5_exact : (q11EdgeS001G030082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F00LogP5 := by
  have hBridge1 : q11EdgeS001G030082F00LogP5 = N3.frac (401861155991940082215117255084543965987349563023094014455377097573327418181202382363923709763465422479348001) (3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001) := rfl
  have hBridge2 : q11EdgeS001G030082F00LogP4 = N3.frac (121132539838800775430821371152693378325761748219086468052685081936720463094358119158401) (672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001) := rfl
  have hBridge3 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt4 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge8 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge10 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge9.trans hBridge8
  have hInt11 : (672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (121132539838800775430821371152693378325761748219086468052685081936720463094358119158401 : Int) * (3317532650819703549601 : Int) * (3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001 : Int) = (401861155991940082215117255084543965987349563023094014455377097573327418181202382363923709763465422479348001 : Int) * 672464615304822149310044584388640114416061568888668687065715919875463715275343599826562119642256001 * 5092339610379836766564001 := rfl
  have hBridge15 : (q11EdgeS001G030082F00LogP4 * (q11EdgeS001G030082F00LogY ^ 2)) = N3.frac (401861155991940082215117255084543965987349563023094014455377097573327418181202382363923709763465422479348001) (3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (401861155991940082215117255084543965987349563023094014455377097573327418181202382363923709763465422479348001 : Int) * 3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001 = (401861155991940082215117255084543965987349563023094014455377097573327418181202382363923709763465422479348001 : Int) * 3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001 := rfl
  have hBridge19 : (q11EdgeS001G030082F00LogP4 * (q11EdgeS001G030082F00LogY ^ 2)) = q11EdgeS001G030082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 4 q11EdgeS001G030082F00LogP4 q11EdgeS001G030082F00LogP5 q11EdgeS001G030082F00LogP4_exact hBridge19
theorem q11EdgeS001G030082F00LogP6_exact : (q11EdgeS001G030082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F00LogP6 := by
  have hBridge1 : q11EdgeS001G030082F00LogP6 = N3.frac (1333187506099411375605690272859592502378746116564523746447311909248358890658199927813809585487286222480357650942681304535843697601) (17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001) := rfl
  have hBridge2 : q11EdgeS001G030082F00LogP5 = N3.frac (401861155991940082215117255084543965987349563023094014455377097573327418181202382363923709763465422479348001) (3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001) := rfl
  have hBridge3 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hInt4 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge8 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge10 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge9.trans hBridge8
  have hInt11 : (3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (401861155991940082215117255084543965987349563023094014455377097573327418181202382363923709763465422479348001 : Int) * (3317532650819703549601 : Int) * (17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001 : Int) = (1333187506099411375605690272859592502378746116564523746447311909248358890658199927813809585487286222480357650942681304535843697601 : Int) * 3424418197095584840042962672843891151958851951287955453265771120844695737068356374643004135355747845721300068404284792820001 * 5092339610379836766564001 := rfl
  have hBridge15 : (q11EdgeS001G030082F00LogP5 * (q11EdgeS001G030082F00LogY ^ 2)) = N3.frac (1333187506099411375605690272859592502378746116564523746447311909248358890658199927813809585487286222480357650942681304535843697601) (17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1333187506099411375605690272859592502378746116564523746447311909248358890658199927813809585487286222480357650942681304535843697601 : Int) * 17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001 = (1333187506099411375605690272859592502378746116564523746447311909248358890658199927813809585487286222480357650942681304535843697601 : Int) * 17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001 := rfl
  have hBridge19 : (q11EdgeS001G030082F00LogP5 * (q11EdgeS001G030082F00LogY ^ 2)) = q11EdgeS001G030082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00LogY ^ 2) 5 q11EdgeS001G030082F00LogP5 q11EdgeS001G030082F00LogP6 q11EdgeS001G030082F00LogP5_exact hBridge19
def q11EdgeS001G030082F00LogPositive : QI := ⟨((1171255120777 : Rat) / 549755813888), ((585627560389 : Rat) / 274877906944)⟩
theorem q11EdgeS001G030082F00LogPositive_exact : logPos q11EdgeS001G030082F00LogArgument q11EdgeS001G030082F00LogK = q11EdgeS001G030082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082F00LogArgument q11EdgeS001G030082F00LogK q11EdgeS001G030082F00LogDown q11EdgeS001G030082F00LogUp q11EdgeS001G030082F00LogY q11EdgeS001G030082F00LogH0 q11EdgeS001G030082F00LogP6 q11EdgeS001G030082F00LogPositive
    q11EdgeS001G030082F00LogDown_exact q11EdgeS001G030082F00LogUp_exact q11EdgeS001G030082F00LogY_exact q11EdgeS001G030082F00LogH0_exact q11EdgeS001G030082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F00LogDown = N3.frac (1157109654225) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082F00LogUp = N3.frac (578554827113) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G030082F00LogY = N3.frac (57598026449) (2256621282001) := rfl
  have hBridge7 : q11EdgeS001G030082F00LogH0 = N3.frac (11868186777037197768059379259227186436097805691407145765621787584180294688403043538848038913361343008751935680148344245840016108) (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465) := rfl
  have hBridge8 : q11EdgeS001G030082F00LogP6 = N3.frac (1333187506099411375605690272859592502378746116564523746447311909248358890658199927813809585487286222480357650942681304535843697601) (17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1157109654225 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157109654224 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2256621282001 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2256621282000 rfl
  have hInt15 : (0 : Int) * 2256621282001 ≤ (57598026449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57598026449 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G030082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57598026449 : Int) * (11868186777037197768059379259227186436097805691407145765621787584180294688403043538848038913361343008751935680148344245840016108 : Int) * (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 : Int) = (683584135885460582901527893975489511646215460564531513835882076204276427447252715322667904323567854112255229785131136115450206011170040492 : Int) * 2256621282001 * 11865609052936201470748865661404082841537422011212765645565896933726870728941854838138009329007666285424304737020846807121303465 := rfl
  have hBridge21 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0) = N3.frac (683584135885460582901527893975489511646215460564531513835882076204276427447252715322667904323567854112255229785131136115450206011170040492) (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (683584135885460582901527893975489511646215460564531513835882076204276427447252715322667904323567854112255229785131136115450206011170040492 : Int) * (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 : Int) = (1367168271770921165803055787950979023292430921129063027671764152408552854894505430645335808647135708224510459570262272230900412022340080984 : Int) * 1 * 26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) = N3.frac (1367168271770921165803055787950979023292430921129063027671764152408552854894505430645335808647135708224510459570262272230900412022340080984) (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39351639866793680830611748836615343101763493096334851579675252000856462385264572204039533997466725115450043258323724875360802843611865547623950855546218948666001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57598026449 : Int) * (1333187506099411375605690272859592502378746116564523746447311909248358890658199927813809585487286222480357650942681304535843697601 : Int) * (39351639866793680830611748836615343101763493096334851579675252000856462385264572204039533997466725115450043258323724875360802843611865547623950855546218948666001 : Int) = (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849 : Int) * 2256621282001 * 17438300427575353572414005746775071447729401510132138414426741129370433564906529039140129614548049354891927855605871640230855968667424227392039384001 := rfl
  have hBridge31 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) = N3.frac (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849) (39351639866793680830611748836615343101763493096334851579675252000856462385264572204039533997466725115450043258323724875360802843611865547623950855546218948666001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2256621282001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57598026449 : Int) * (57598026449 : Int) * (5092339610379836766564001 : Int) = (3317532650819703549601 : Int) * 2256621282001 * 2256621282001 := rfl
  have hBridge36 : (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) = N3.frac (3317532650819703549601) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G030082F00LogY ^ 2) = (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogY) := pow_two q11EdgeS001G030082F00LogY
  have hBridge38 : (q11EdgeS001G030082F00LogY ^ 2) = N3.frac (3317532650819703549601) (5092339610379836766564001) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5092339610379836766564001 - (3317532650819703549601 : Int) * 1) * (5092339610379836766564001 : Int) = (5089022077729017063014400 : Int) * 1 * 5092339610379836766564001 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2)) = N3.frac (5089022077729017063014400) (5092339610379836766564001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39351639866793680830611748836615343101763493096334851579675252000856462385264572204039533997466725115450043258323724875360802843611865547623950855546218948666001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5092339610379836766564001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39326003251777808266508077548025891326421114514210088797804243383127416468037498945268473772686886512204177997860960813351617956680781829939041467119262131814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5089022077729017063014400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849 : Int) * 5092339610379836766564001 * (39326003251777808266508077548025891326421114514210088797804243383127416468037498945268473772686886512204177997860960813351617956680781829939041467119262131814400 : Int) = (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849 : Int) * 39351639866793680830611748836615343101763493096334851579675252000856462385264572204039533997466725115450043258323724875360802843611865547623950855546218948666001 * (5089022077729017063014400 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))) = N3.frac (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849) (39326003251777808266508077548025891326421114514210088797804243383127416468037498945268473772686886512204177997860960813351617956680781829939041467119262131814400) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39326003251777808266508077548025891326421114514210088797804243383127416468037498945268473772686886512204177997860960813351617956680781829939041467119262131814400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849 : Int) * (19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200 : Int) = (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849 : Int) * 1 * 39326003251777808266508077548025891326421114514210088797804243383127416468037498945268473772686886512204177997860960813351617956680781829939041467119262131814400 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2)))) = N3.frac (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849) (19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G030082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G030082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G030082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G030082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((578554827113 : Int) * 1099511627776 - (1157109654225 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G030082F00LogUp - q11EdgeS001G030082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1157109654225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1157109654225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1157109654225 : Int) = (1 : Int) * 1099511627776 * (1157109654225 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G030082F00LogUp - q11EdgeS001G030082F00LogDown) / q11EdgeS001G030082F00LogDown) = N3.frac (1) (1157109654225) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1367168271770921165803055787950979023292430921129063027671764152408552854894505430645335808647135708224510459570262272230900412022340080984 : Int) * 19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200 - (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849 : Int) * 26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465) * (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) = (33131188185775441414281384582566940359819153870993767429203996081518911300753514264967324319236981370024478696135695866802187857051809495550314274352379529169743 : Int) * 26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 * 19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) = N3.frac (33131188185775441414281384582566940359819153870993767429203996081518911300753514264967324319236981370024478696135695866802187857051809495550314274352379529169743) (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G030082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((33131188185775441414281384582566940359819153870993767429203996081518911300753514264967324319236981370024478696135695866802187857051809495550314274352379529169743 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600) * (12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 : Int) = (26367897946939399133007477514613315160412103707846581492725896488977021630967152422524712664349262523708715852110784815538451731691254309871482215783615337654875835740308566227 : Int) * 648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) + ((q11EdgeS001G030082F00LogK : Rat) * L2.lo)) = N3.frac (26367897946939399133007477514613315160412103707846581492725896488977021630967152422524712664349262523708715852110784815538451731691254309871482215783615337654875835740308566227) (12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1367168271770921165803055787950979023292430921129063027671764152408552854894505430645335808647135708224510459570262272230900412022340080984 : Int) * 19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200 + (76788969237790245235468021731068835815373114237339475762960841133839663093975298460949695252346438395656938361976067561633348962952355848849 : Int) * 26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465) * (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) = (33131188185775441419349456552261096545360043305244310593018621621183316701108929779800742083439351068447158582790560800915545788942229954618115305907235015193777 : Int) * 26776185912759562436184526930354208207565784192759507007873684719712165959126769839025838959791377690171380135900080487348703401506463433465 * 19663001625888904133254038774012945663210557257105044398902121691563708234018749472634236886343443256102088998930480406675808978340390914969520733559631065907200 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) = N3.frac (33131188185775441419349456552261096545360043305244310593018621621183316701108929779800742083439351068447158582790560800915545788942229954618115305907235015193777) (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1157109654225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((33131188185775441419349456552261096545360043305244310593018621621183316701108929779800742083439351068447158582790560800915545788942229954618115305907235015193777 : Int) * 1157109654225 + (1 : Int) * 648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600) * (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) = (33131188186336217186179381634590977561129534049064353919806868015536201926533039149475220768948764433872001559885607375575202352590500207027894347817980234658993 : Int) * 648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 * 1157109654225 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) + ((q11EdgeS001G030082F00LogUp - q11EdgeS001G030082F00LogDown) / q11EdgeS001G030082F00LogDown)) = N3.frac (33131188186336217186179381634590977561129534049064353919806868015536201926533039149475220768948764433872001559885607375575202352590500207027894347817980234658993) (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G030082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((33131188186336217186179381634590977561129534049064353919806868015536201926533039149475220768948764433872001559885607375575202352590500207027894347817980234658993 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600) * (12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 : Int) = (26367897946950095082063046862242615062574703843968290708104862192988379701746396558037497690229687772076756171849133059082593907488388867056435622352548813265060172452619423533 : Int) * 648879053654333836397383279542427206885948389484466465163770015821602371722618732596929817249333627451368936964705853420301696285232900193994184207467825174937600 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) + ((q11EdgeS001G030082F00LogUp - q11EdgeS001G030082F00LogDown) / q11EdgeS001G030082F00LogDown)) + ((q11EdgeS001G030082F00LogK : Rat) * L2.hi)) = N3.frac (26367897946950095082063046862242615062574703843968290708104862192988379701746396558037497690229687772076756171849133059082593907488388867056435622352548813265060172452619423533) (12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2342510241554 : Int) * 12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 ≤ (26367897946939399133007477514613315160412103707846581492725896488977021630967152422524712664349262523708715852110784815538451731691254309871482215783615337654875835740308566227 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2168414589179394366967724249000646107483985829622814165782938322150352660991293543971315404429845927871664509462785316062276220976417889444085033484769649995069668765468721152 rfl
  have hInt114 : (26367897946939399133007477514613315160412103707846581492725896488977021630967152422524712664349262523708715852110784815538451731691254309871482215783615337654875835740308566227 : Int) * 1099511627776 < ((2342510241554 : Int)+1) * 12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10207971169303230381212346237877314228933181633383519474578275663704795115090148957038240741225473809588833098048846714812008452432717932737505699232130702004930331234531278847 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) + ((q11EdgeS001G030082F00LogK : Rat) * L2.lo))) = N3.frac (2342510241554) 1099511627776 := root129_rdn_cert (2342510241554 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2342510241556 : Int)-1) * 12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 < (26367897946950095082063046862242615062574703843968290708104862192988379701746396558037497690229687772076756171849133059082593907488388867056435622352548813265060172452619423533 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1552349187394992909129595820200704066846493419282834454227849531176945077474043307906411627007625681121946570721400305469758874496358418586871221178844199966856603803590852607 rfl
  have hInt118 : (26367897946950095082063046862242615062574703843968290708104862192988379701746396558037497690229687772076756171849133059082593907488388867056435622352548813265060172452619423533 : Int) * 1099511627776 ≤ (2342510241556 : Int) * 12376385758482624748180070486877960336417167463006333640361213985855147776081442501009556145655319737460497607511632030874284673409135822181590732716900352000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10824036571087631839050474666677256269570674043723499186133364454678202698607399193103144518647694056338551036790231725404525798912777403594719511538056152033143396196409147392 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) + ((q11EdgeS001G030082F00LogUp - q11EdgeS001G030082F00LogDown) / q11EdgeS001G030082F00LogDown)) + ((q11EdgeS001G030082F00LogK : Rat) * L2.hi))) = N3.frac (2342510241556) 1099511627776 := root129_rup_cert (2342510241556 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G030082F00LogPositive.lo = N3.frac (1171255120777) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G030082F00LogPositive.hi = N3.frac (585627560389) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2342510241554 : Int) * 549755813888 = (1171255120777 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) + ((q11EdgeS001G030082F00LogK : Rat) * L2.lo))) = q11EdgeS001G030082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2342510241556 : Int) * 274877906944 = (585627560389 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082F00LogY * q11EdgeS001G030082F00LogP6) / ((1 : Rat) - (q11EdgeS001G030082F00LogY ^ 2))))) + ((q11EdgeS001G030082F00LogUp - q11EdgeS001G030082F00LogDown) / q11EdgeS001G030082F00LogDown)) + ((q11EdgeS001G030082F00LogK : Rat) * L2.hi))) = q11EdgeS001G030082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G030082F00LogValue : QI := ⟨((1171255120777 : Rat) / 549755813888), ((585627560389 : Rat) / 274877906944)⟩
theorem q11EdgeS001G030082F00LogValue_exact : logI q11EdgeS001G030082F00LogArgument = q11EdgeS001G030082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082F00LogArgument q11EdgeS001G030082F00LogK q11EdgeS001G030082F00LogPositive q11EdgeS001G030082F00LogValue q11EdgeS001G030082F00LogK_exact q11EdgeS001G030082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F00LogArgument = N3.frac (338739271164039959683422548784206977827721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (338739271164039959683422548784206977827721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 338739271164039959683422548784206977827720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F00LogPositive.lo = N3.frac (1171255120777) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G030082F00LogPositive.hi = N3.frac (585627560389) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G030082F00LogValue.lo = N3.frac (1171255120777) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G030082F00LogValue.hi = N3.frac (585627560389) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1171255120777 : Int) * 549755813888 = (1171255120777 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G030082F00LogPositive.lo = q11EdgeS001G030082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (585627560389 : Int) * 274877906944 = (585627560389 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G030082F00LogPositive.hi = q11EdgeS001G030082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082F00AtanMagnitude : Rat := ((581484953343453392061 : Rat) / 24789517930000000000)
def q11EdgeS001G030082F00AtanReduced : Rat := ((24789517930000000000 : Rat) / 581484953343453392061)
def q11EdgeS001G030082F00AtanRatio : Rat := ((24789517930000000000 : Rat) / 581484953343453392061)
def q11EdgeS001G030082F00AtanDown : Rat := ((11718430139 : Rat) / 274877906944)
def q11EdgeS001G030082F00AtanUp : Rat := ((46873720557 : Rat) / 1099511627776)
def q11EdgeS001G030082F00AtanIndex : Nat := 0
theorem q11EdgeS001G030082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082F00AtanArgument = q11EdgeS001G030082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082F00AtanArgument = N3.frac (581484953343453392061) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (581484953343453392061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581484953343453392061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082F00AtanMagnitude = N3.frac (581484953343453392061) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (581484953343453392061 : Int) * 24789517930000000000 = (581484953343453392061 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082F00AtanArgument = q11EdgeS001G030082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082F00AtanMagnitude = q11EdgeS001G030082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G030082F00AtanMagnitude = N3.frac (581484953343453392061) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (581484953343453392061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556695435413453392060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (581484953343453392061 : Int) = (24789517930000000000 : Int) * 1 * (581484953343453392061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082F00AtanMagnitude) = N3.frac (24789517930000000000) (581484953343453392061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082F00AtanReduced = N3.frac (24789517930000000000) (581484953343453392061) := rfl
  have hInt14 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 581484953343453392061 = (24789517930000000000 : Int) * 581484953343453392061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082F00AtanMagnitude) = q11EdgeS001G030082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082F00AtanIndex_exact : atIdx q11EdgeS001G030082F00AtanReduced = q11EdgeS001G030082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G030082F00AtanReduced = N3.frac (24789517930000000000) (581484953343453392061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (581484953343453392061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581484953343453392060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 581484953343453392061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 383168809903453392060 rfl
  have hBridge13 : q11EdgeS001G030082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082F00AtanIndex]
theorem q11EdgeS001G030082F00AtanRatio_exact : (q11EdgeS001G030082F00AtanReduced - (q11EdgeS001G030082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082F00AtanReduced * ((q11EdgeS001G030082F00AtanIndex : Rat) / 4)) = q11EdgeS001G030082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G030082F00AtanReduced = N3.frac (24789517930000000000) (581484953343453392061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 581484953343453392061) * (581484953343453392061 : Int) = (24789517930000000000 : Int) * 581484953343453392061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082F00AtanReduced - ((q11EdgeS001G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (581484953343453392061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 581484953343453392061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082F00AtanReduced * ((q11EdgeS001G030082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082F00AtanReduced * ((q11EdgeS001G030082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (581484953343453392061 : Int) = (24789517930000000000 : Int) * 581484953343453392061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F00AtanReduced - ((q11EdgeS001G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F00AtanReduced * ((q11EdgeS001G030082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (581484953343453392061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082F00AtanRatio = N3.frac (24789517930000000000) (581484953343453392061) := rfl
  have hInt35 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (581484953343453392061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 581484953343453392061 = (24789517930000000000 : Int) * 581484953343453392061 := rfl
  have hBridge38 : ((q11EdgeS001G030082F00AtanReduced - ((q11EdgeS001G030082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F00AtanReduced * ((q11EdgeS001G030082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082F00AtanDown_exact : rdn q11EdgeS001G030082F00AtanRatio = q11EdgeS001G030082F00AtanDown := by
  have hBridge1 : q11EdgeS001G030082F00AtanRatio = N3.frac (24789517930000000000) (581484953343453392061) := rfl
  have hInt2 : 0 < (581484953343453392061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (46873720556 : Int) * 581484953343453392061 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 456905832202377094084 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((46873720556 : Int)+1) * 581484953343453392061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124579121141076297976 rfl
  have hBridge5 : (rdn q11EdgeS001G030082F00AtanRatio) = N3.frac (46873720556) 1099511627776 := root129_rdn_cert (46873720556 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46873720556 : Int) * 274877906944 = (11718430139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082F00AtanRatio) = q11EdgeS001G030082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082F00AtanUp_exact : rup q11EdgeS001G030082F00AtanRatio = q11EdgeS001G030082F00AtanUp := by
  have hBridge1 : q11EdgeS001G030082F00AtanRatio = N3.frac (24789517930000000000) (581484953343453392061) := rfl
  have hInt2 : 0 < (581484953343453392061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((46873720557 : Int)-1) * 581484953343453392061 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456905832202377094083 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (46873720557 : Int) * 581484953343453392061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124579121141076297977 rfl
  have hBridge5 : (rup q11EdgeS001G030082F00AtanRatio) = N3.frac (46873720557) 1099511627776 := root129_rup_cert (46873720557 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F00AtanUp = N3.frac (46873720557) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (46873720557 : Int) * 1099511627776 = (46873720557 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082F00AtanRatio) = q11EdgeS001G030082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082F00AtanH0 : Rat := ((8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G030082F00AtanH1 : Rat := ((37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G030082F00AtanH2 : Rat := ((298544372333406369837786952555053044601146621076385483940383993937121133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G030082F00AtanH3 : Rat := ((564392343329045067376424875005601333689466836175 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G030082F00AtanH4 : Rat := ((829900606540753945576607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G030082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F00AtanP1 : Rat := ((137321604922623559321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G030082F00AtanP2 : Rat := ((18857223178525110959531973982150805981041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G030082F00AtanP3 : Rat := ((2589504151259164959122208641175071474926486446980942664833161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G030082F00AtanP4 : Rat := ((355594866004704688798492061136434864091278261076936136697148336994441738451443681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G030082F00AtanP5 : Rat := ((48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G030082F00AtanP6 : Rat := ((6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G030082F00AtanH6_exact : hsum (-q11EdgeS001G030082F00AtanDown ^ 2) 6 0 = q11EdgeS001G030082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge8 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (-137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082F00AtanH5_exact : hsum (-q11EdgeS001G030082F00AtanDown ^ 2) 5 1 = q11EdgeS001G030082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge8 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (-137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-137321604922623559321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH6)) = q11EdgeS001G030082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F00AtanDown ^ 2) 5 0 q11EdgeS001G030082F00AtanH6 q11EdgeS001G030082F00AtanH5 q11EdgeS001G030082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fca7b15c30fdc729 : q11EdgeS001G030082F00AtanH4 = N3.frac (829900606540753945576607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanH4_exact : hsum (-q11EdgeS001G030082F00AtanDown ^ 2) 4 2 = q11EdgeS001G030082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge8 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (-137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F00AtanH4 = N3.frac (829900606540753945576607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fca7b15c30fdc729
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-137321604922623559321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-137321604922623559321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH5) = N3.frac (-137321604922623559321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-137321604922623559321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829900606540753945576607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH5)) = N3.frac (829900606540753945576607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829900606540753945576607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829900606540753945576607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH5)) = q11EdgeS001G030082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F00AtanDown ^ 2) 4 1 q11EdgeS001G030082F00AtanH5 q11EdgeS001G030082F00AtanH4 q11EdgeS001G030082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_041fc2f46548f8e8 : q11EdgeS001G030082F00AtanH3 = N3.frac (564392343329045067376424875005601333689466836175) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanH3_exact : hsum (-q11EdgeS001G030082F00AtanDown ^ 2) 3 3 = q11EdgeS001G030082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge8 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (-137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F00AtanH3 = N3.frac (564392343329045067376424875005601333689466836175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_041fc2f46548f8e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F00AtanH4 = N3.frac (829900606540753945576607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fca7b15c30fdc729
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-137321604922623559321 : Int) * (829900606540753945576607 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-113963283216435074665195556628391474014403847 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH4) = N3.frac (-113963283216435074665195556628391474014403847) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-113963283216435074665195556628391474014403847 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564392343329045067376424875005601333689466836175 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH4)) = N3.frac (564392343329045067376424875005601333689466836175) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564392343329045067376424875005601333689466836175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564392343329045067376424875005601333689466836175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH4)) = q11EdgeS001G030082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F00AtanDown ^ 2) 3 2 q11EdgeS001G030082F00AtanH4 q11EdgeS001G030082F00AtanH3 q11EdgeS001G030082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_46fba1b8008ad219 : q11EdgeS001G030082F00AtanH2 = N3.frac (298544372333406369837786952555053044601146621076385483940383993937121133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanH2_exact : hsum (-q11EdgeS001G030082F00AtanDown ^ 2) 2 4 = q11EdgeS001G030082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge8 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (-137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F00AtanH2 = N3.frac (298544372333406369837786952555053044601146621076385483940383993937121133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_46fba1b8008ad219
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F00AtanH3 = N3.frac (564392343329045067376424875005601333689466836175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_041fc2f46548f8e8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-137321604922623559321 : Int) * (564392343329045067376424875005601333689466836175 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-77503262391984841096182145964124061628407256148876746018567301237175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH3) = N3.frac (-77503262391984841096182145964124061628407256148876746018567301237175) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-77503262391984841096182145964124061628407256148876746018567301237175 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298544372333406369837786952555053044601146621076385483940383993937121133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH3)) = N3.frac (298544372333406369837786952555053044601146621076385483940383993937121133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298544372333406369837786952555053044601146621076385483940383993937121133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298544372333406369837786952555053044601146621076385483940383993937121133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH3)) = q11EdgeS001G030082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F00AtanDown ^ 2) 2 3 q11EdgeS001G030082F00AtanH3 q11EdgeS001G030082F00AtanH2 q11EdgeS001G030082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d613d6a088d1e06c : q11EdgeS001G030082F00AtanH1 = N3.frac (37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanH1_exact : hsum (-q11EdgeS001G030082F00AtanDown ^ 2) 1 5 = q11EdgeS001G030082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge8 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (-137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F00AtanH1 = N3.frac (37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d613d6a088d1e06c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F00AtanH2 = N3.frac (298544372333406369837786952555053044601146621076385483940383993937121133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_46fba1b8008ad219
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-137321604922623559321 : Int) * (298544372333406369837786952555053044601146621076385483940383993937121133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-40996592349440656907443387187164477957749789459257119512297021837905913783621715996388230693 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH2) = N3.frac (-40996592349440656907443387187164477957749789459257119512297021837905913783621715996388230693) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-40996592349440656907443387187164477957749789459257119512297021837905913783621715996388230693 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH2)) = N3.frac (37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH2)) = q11EdgeS001G030082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F00AtanDown ^ 2) 1 4 q11EdgeS001G030082F00AtanH2 q11EdgeS001G030082F00AtanH1 q11EdgeS001G030082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d916d4f01bc9f08c : q11EdgeS001G030082F00AtanH0 = N3.frac (8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanH0_exact : hsum (-q11EdgeS001G030082F00AtanDown ^ 2) 0 6 = q11EdgeS001G030082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge8 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (-137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F00AtanH0 = N3.frac (8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d916d4f01bc9f08c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F00AtanH1 = N3.frac (37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d613d6a088d1e06c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-137321604922623559321 : Int) * (37603428250311862217333432934618143938273386125487244792243578482231060505842840614272795277787 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-5163763117925547234885797260632101808695816611579745762675554301485246279765418242109517865695000823599802868102627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH1) = N3.frac (-5163763117925547234885797260632101808695816611579745762675554301485246279765418242109517865695000823599802868102627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-5163763117925547234885797260632101808695816611579745762675554301485246279765418242109517865695000823599802868102627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH1)) = N3.frac (8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F00AtanDown ^ 2)) * q11EdgeS001G030082F00AtanH1)) = q11EdgeS001G030082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F00AtanDown ^ 2) 0 5 q11EdgeS001G030082F00AtanH1 q11EdgeS001G030082F00AtanH0 q11EdgeS001G030082F00AtanH1_exact hBridge33
theorem q11EdgeS001G030082F00AtanP0_exact : (q11EdgeS001G030082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3964791480baf22a : q11EdgeS001G030082F00AtanP1 = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanP1_exact : (q11EdgeS001G030082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G030082F00AtanP1 = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3964791480baf22a
  have hBridge2 : q11EdgeS001G030082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge10 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (137321604922623559321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F00AtanP0 * (q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137321604922623559321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (137321604922623559321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F00AtanP0 * (q11EdgeS001G030082F00AtanDown ^ 2)) = q11EdgeS001G030082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00AtanDown ^ 2) 0 q11EdgeS001G030082F00AtanP0 q11EdgeS001G030082F00AtanP1 q11EdgeS001G030082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a1b173d9173ac75a : q11EdgeS001G030082F00AtanP2 = N3.frac (18857223178525110959531973982150805981041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanP2_exact : (q11EdgeS001G030082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G030082F00AtanP2 = N3.frac (18857223178525110959531973982150805981041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a1b173d9173ac75a
  have hBridge2 : q11EdgeS001G030082F00AtanP1 = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_3964791480baf22a
  have hBridge3 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge10 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137321604922623559321 : Int) * (137321604922623559321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (18857223178525110959531973982150805981041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F00AtanP1 * (q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (18857223178525110959531973982150805981041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18857223178525110959531973982150805981041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (18857223178525110959531973982150805981041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F00AtanP1 * (q11EdgeS001G030082F00AtanDown ^ 2)) = q11EdgeS001G030082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00AtanDown ^ 2) 1 q11EdgeS001G030082F00AtanP1 q11EdgeS001G030082F00AtanP2 q11EdgeS001G030082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9580d283de029974 : q11EdgeS001G030082F00AtanP3 = N3.frac (2589504151259164959122208641175071474926486446980942664833161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanP3_exact : (q11EdgeS001G030082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G030082F00AtanP3 = N3.frac (2589504151259164959122208641175071474926486446980942664833161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9580d283de029974
  have hBridge2 : q11EdgeS001G030082F00AtanP2 = N3.frac (18857223178525110959531973982150805981041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a1b173d9173ac75a
  have hBridge3 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge10 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18857223178525110959531973982150805981041 : Int) * (137321604922623559321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (2589504151259164959122208641175071474926486446980942664833161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F00AtanP2 * (q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (2589504151259164959122208641175071474926486446980942664833161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2589504151259164959122208641175071474926486446980942664833161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (2589504151259164959122208641175071474926486446980942664833161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F00AtanP2 * (q11EdgeS001G030082F00AtanDown ^ 2)) = q11EdgeS001G030082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00AtanDown ^ 2) 2 q11EdgeS001G030082F00AtanP2 q11EdgeS001G030082F00AtanP3 q11EdgeS001G030082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ebc55e55e9ea9e99 : q11EdgeS001G030082F00AtanP4 = N3.frac (355594866004704688798492061136434864091278261076936136697148336994441738451443681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanP4_exact : (q11EdgeS001G030082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G030082F00AtanP4 = N3.frac (355594866004704688798492061136434864091278261076936136697148336994441738451443681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ebc55e55e9ea9e99
  have hBridge2 : q11EdgeS001G030082F00AtanP3 = N3.frac (2589504151259164959122208641175071474926486446980942664833161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_9580d283de029974
  have hBridge3 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge10 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2589504151259164959122208641175071474926486446980942664833161 : Int) * (137321604922623559321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (355594866004704688798492061136434864091278261076936136697148336994441738451443681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F00AtanP3 * (q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (355594866004704688798492061136434864091278261076936136697148336994441738451443681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (355594866004704688798492061136434864091278261076936136697148336994441738451443681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (355594866004704688798492061136434864091278261076936136697148336994441738451443681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F00AtanP3 * (q11EdgeS001G030082F00AtanDown ^ 2)) = q11EdgeS001G030082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00AtanDown ^ 2) 3 q11EdgeS001G030082F00AtanP3 q11EdgeS001G030082F00AtanP4 q11EdgeS001G030082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dbcf27ad119f48a1 : q11EdgeS001G030082F00AtanP5 = N3.frac (48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanP5_exact : (q11EdgeS001G030082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G030082F00AtanP5 = N3.frac (48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dbcf27ad119f48a1
  have hBridge2 : q11EdgeS001G030082F00AtanP4 = N3.frac (355594866004704688798492061136434864091278261076936136697148336994441738451443681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_ebc55e55e9ea9e99
  have hBridge3 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge10 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (355594866004704688798492061136434864091278261076936136697148336994441738451443681 : Int) * (137321604922623559321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F00AtanP4 * (q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F00AtanP4 * (q11EdgeS001G030082F00AtanDown ^ 2)) = q11EdgeS001G030082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00AtanDown ^ 2) 4 q11EdgeS001G030082F00AtanP4 q11EdgeS001G030082F00AtanP5 q11EdgeS001G030082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4ccae5e1c0a214c6 : q11EdgeS001G030082F00AtanP6 = N3.frac (6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanP6_exact : (q11EdgeS001G030082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G030082F00AtanP6 = N3.frac (6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4ccae5e1c0a214c6
  have hBridge2 : q11EdgeS001G030082F00AtanP5 = N3.frac (48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dbcf27ad119f48a1
  have hBridge3 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11718430139 : Int) * (11718430139 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (137321604922623559321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F00AtanDown ^ 2) = (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanDown) := pow_two q11EdgeS001G030082F00AtanDown
  have hBridge10 : (q11EdgeS001G030082F00AtanDown ^ 2) = N3.frac (137321604922623559321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48830857702011320361664465327283682761795403725787679164249984922939282317228538514018239695194100601 : Int) * (137321604922623559321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F00AtanP5 * (q11EdgeS001G030082F00AtanDown ^ 2)) = N3.frac (6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F00AtanP5 * (q11EdgeS001G030082F00AtanDown ^ 2)) = q11EdgeS001G030082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F00AtanDown ^ 2) 5 q11EdgeS001G030082F00AtanP5 q11EdgeS001G030082F00AtanP6 q11EdgeS001G030082F00AtanP5_exact hBridge19
def q11EdgeS001G030082F00AtanSeries : QI := ⟨((7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Rat) / (3465 * 2 ^ 494)), ((7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS001G030082F00AtanShifted : QI := ⟨((7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Rat) / (3465 * 2 ^ 494)), ((7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Rat) / (3465 * 2 ^ 494))⟩
def q11EdgeS001G030082F00AtanPositive : QI := ⟨((5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101 : Rat) / (66089630126953125 * 2 ^ 494)), ((5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507 : Rat) / (66089630126953125 * 2 ^ 494))⟩
def q11EdgeS001G030082F00AtanValue : QI := ⟨((1680263471363 : Rat) / 1099511627776), ((1680263471365 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_36381cee1631ac7e : q11EdgeS001G030082F00AtanSeries.lo = N3.frac (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e85a11ae280514f : q11EdgeS001G030082F00AtanSeries.hi = N3.frac (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanSeries_exact : atser q11EdgeS001G030082F00AtanRatio = q11EdgeS001G030082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082F00AtanRatio q11EdgeS001G030082F00AtanDown q11EdgeS001G030082F00AtanUp q11EdgeS001G030082F00AtanH0 q11EdgeS001G030082F00AtanP6 q11EdgeS001G030082F00AtanSeries
    q11EdgeS001G030082F00AtanDown_exact q11EdgeS001G030082F00AtanUp_exact q11EdgeS001G030082F00AtanH0_exact q11EdgeS001G030082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F00AtanDown = N3.frac (11718430139) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G030082F00AtanUp = N3.frac (46873720557) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082F00AtanH0 = N3.frac (8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d916d4f01bc9f08c
  have hBridge7 : q11EdgeS001G030082F00AtanP6 = N3.frac (6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_4ccae5e1c0a214c6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (11718430139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11718430139 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (11718430139 : Int) * (8527833203788753857174293824426719262853885219148593548264876736055478874860099254792292517957819542638585571282717213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (99932817635643062189163746128203641406718831705317498555448082698912471623238396515889440827341111259179196742849926278633282607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanH0) = N3.frac (99932817635643062189163746128203641406718831705317498555448082698912471623238396515889440827341111259179196742849926278633282607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11718430139 : Int) * (6705531749388448275948575661258650280061759321825427048136600611442150309433486296011432004202965547361595238455965251921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (78578305350054987095318377843015222116336511218243284817429744394129522441033541827023840286601206143380749573441275032447774047019 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanP6) = N3.frac (78578305350054987095318377843015222116336511218243284817429744394129522441033541827023840286601206143380749573441275032447774047019) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (78578305350054987095318377843015222116336511218243284817429744394129522441033541827023840286601206143380749573441275032447774047019 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (6044485026927306699639875218693478624333577786018714216725364953394578649310272448232603098969323549490826890264713464034444157463 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanP6) / (13 : Rat)) = N3.frac (6044485026927306699639875218693478624333577786018714216725364953394578649310272448232603098969323549490826890264713464034444157463) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : ((99932817635643062189163746128203641406718831705317498555448082698912471623238396515889440827341111259179196742849926278633282607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (6044485026927306699639875218693478624333577786018714216725364953394578649310272448232603098969323549490826890264713464034444157463 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanH0) - ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanP6) / (13 : Rat))) = N3.frac (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt37 : ((99932817635643062189163746128203641406718831705317498555448082698912471623238396515889440827341111259179196742849926278633282607 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (6044485026927306699639875218693478624333577786018714216725364953394578649310272448232603098969323549490826890264713464034444157463 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7550710216660566132079190644051298108278309853367169174034082874303471529418771208530656093754031115026508318258195206303829700392356403528668605376847 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanH0) + ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanP6) / (13 : Rat))) = N3.frac (7550710216660566132079190644051298108278309853367169174034082874303471529418771208530656093754031115026508318258195206303829700392356403528668605376847) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((46873720557 : Int) * 274877906944 - (11718430139 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G030082F00AtanUp - q11EdgeS001G030082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt47 : ((7550710216660566132079190644051298108278309853367169174034082874303471529418771208530656093754031115026508318258195206303829700392356403528668605376847 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 494 : Nat) : Int)) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanH0) + ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F00AtanUp - q11EdgeS001G030082F00AtanDown)) = N3.frac (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082F00AtanSeries.lo = N3.frac (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36381cee1631ac7e
  have hBridge52 : q11EdgeS001G030082F00AtanSeries.hi = N3.frac (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e85a11ae280514f
  have hInt53 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt54 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanH0) - ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanP6) / (13 : Rat))) = q11EdgeS001G030082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt58 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanH0) + ((q11EdgeS001G030082F00AtanDown * q11EdgeS001G030082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F00AtanUp - q11EdgeS001G030082F00AtanDown)) = q11EdgeS001G030082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0fe5cca8c15c62c8 : q11EdgeS001G030082F00AtanShifted.lo = N3.frac (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c2c70a609f6860a : q11EdgeS001G030082F00AtanShifted.hi = N3.frac (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407) (((3465 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanShifted_exact : atanS q11EdgeS001G030082F00AtanReduced = q11EdgeS001G030082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082F00AtanReduced q11EdgeS001G030082F00AtanRatio q11EdgeS001G030082F00AtanIndex q11EdgeS001G030082F00AtanSeries q11EdgeS001G030082F00AtanShifted
    q11EdgeS001G030082F00AtanIndex_exact q11EdgeS001G030082F00AtanRatio_exact q11EdgeS001G030082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F00AtanSeries.lo = N3.frac (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36381cee1631ac7e
  have hBridge5 : q11EdgeS001G030082F00AtanSeries.hi = N3.frac (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3e85a11ae280514f
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt8 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt9 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082F00AtanSeries.lo) = N3.frac (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt13 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : ((0 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) + (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Int) * 1) * (((3465 * 2 ^ 494 : Nat) : Int) : Int) = (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Int) * 1 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082F00AtanSeries.hi) = N3.frac (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407) (((3465 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082F00AtanShifted.lo = N3.frac (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fe5cca8c15c62c8
  have hBridge17 : q11EdgeS001G030082F00AtanShifted.hi = N3.frac (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c2c70a609f6860a
  have hInt18 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt19 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt20 : (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082F00AtanSeries.lo) = q11EdgeS001G030082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt24 : (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) = (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082F00AtanSeries.hi) = q11EdgeS001G030082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_17251bd45f9c6258 : q11EdgeS001G030082F00AtanPositive.lo = N3.frac (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_321fb501f4f3caff : q11EdgeS001G030082F00AtanPositive.hi = N3.frac (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F00AtanPositive_exact : atanP q11EdgeS001G030082F00AtanMagnitude = q11EdgeS001G030082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082F00AtanMagnitude q11EdgeS001G030082F00AtanReduced q11EdgeS001G030082F00AtanShifted q11EdgeS001G030082F00AtanPositive
    q11EdgeS001G030082F00AtanReduced_exact q11EdgeS001G030082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F00AtanMagnitude = N3.frac (581484953343453392061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (581484953343453392061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556695435413453392060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082F00AtanShifted.lo = N3.frac (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0fe5cca8c15c62c8
  have hBridge24 : q11EdgeS001G030082F00AtanShifted.hi = N3.frac (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407) (((3465 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2c2c70a609f6860a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (7550710216821749887578984428099516155915553738905432682180102527351494795989069777062683217230847242432792526556949903095235288010897036785830191491407 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101 : Int) * 100000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F00AtanShifted.hi) = N3.frac (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((3465 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt42 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((3465 * 2 ^ 494 : Nat) : Int) - (7550710216660566090190909407445062679773974587821362307402388817193782007511992081506226054033843048774568842400783008332399350857892097769970594158257 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) = (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507 : Int) * 200000000000000000000 * ((3465 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F00AtanShifted.lo) = N3.frac (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082F00AtanPositive.lo = N3.frac (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_17251bd45f9c6258
  have hBridge46 : q11EdgeS001G030082F00AtanPositive.hi = N3.frac (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_321fb501f4f3caff
  have hInt47 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F00AtanShifted.hi) = q11EdgeS001G030082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) = (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F00AtanShifted.lo) = q11EdgeS001G030082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082F00AtanValue_exact : atanI q11EdgeS001G030082F00AtanArgument = q11EdgeS001G030082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082F00AtanArgument q11EdgeS001G030082F00AtanMagnitude q11EdgeS001G030082F00AtanPositive q11EdgeS001G030082F00AtanValue
    q11EdgeS001G030082F00AtanMagnitude_exact q11EdgeS001G030082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F00AtanArgument = N3.frac (581484953343453392061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (581484953343453392061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581484953343453392061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F00AtanPositive.lo = N3.frac (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_17251bd45f9c6258
  have hBridge10 : q11EdgeS001G030082F00AtanPositive.hi = N3.frac (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507) (((66089630126953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_321fb501f4f3caff
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1680263471363 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) ≤ (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2353312289989390961616661388825083385997911484406417972518079091634089221843012516801152035430114662248176331395539908868210640879877203155753304942414229099696357376 rfl
  have hInt13 : (5165694743032851434516539281021521346559262904491560862323503722685339998088985921593122918795228201819444731517093654429157339494325899607062958764692884624803277101 : Int) * 1099511627776 < ((1680263471363 : Int)+1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1026956062149644376426224361560329504445492441947996101771601803710258614097764943735366916793322737773323767459358199985766620285352143277464026257585770900303642623 rfl
  have hBridge14 : (rdn q11EdgeS001G030082F00AtanPositive.lo) = N3.frac (1680263471363) 1099511627776 := root129_rdn_cert (1680263471363 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1680263471365 : Int)-1) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) < (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2353313187033540471629499382421919141610413836796723552416132315617401980816752529075806580441386196240741540175735068183689184867830600963995807688171266622128914431 rfl
  have hInt17 : (5165694743035925771489237341773581068616557624058537486841518809603750572268972337535994124741232370525825745546936558873929526900240651591912442492797435592809207507 : Int) * 1099511627776 ≤ (1680263471365 : Int) * ((66089630126953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1026955165105494866413386367963493748832990089557690521873548579726945855124024931460712371782051203780758558679163040670288076297398745469221523511828733377871085568 rfl
  have hBridge18 : (rup q11EdgeS001G030082F00AtanPositive.hi) = N3.frac (1680263471365) 1099511627776 := root129_rup_cert (1680263471365 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082F00AtanValue.lo = N3.frac (1680263471363) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G030082F00AtanValue.hi = N3.frac (1680263471365) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1680263471363 : Int) * 1099511627776 = (1680263471363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082F00AtanPositive.lo) = q11EdgeS001G030082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1680263471365 : Int) * 1099511627776 = (1680263471365 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082F00AtanPositive.hi) = q11EdgeS001G030082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082F00 : EV := ⟨⟨((103908944457 : Rat) / 274877906944), ((51954472229 : Rat) / 137438953472)⟩, ⟨((1171255120777 : Rat) / 1099511627776), ((585627560389 : Rat) / 549755813888)⟩, ⟨((1680263471363 : Rat) / 1099511627776), ((1680263471365 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G030082F00AtU_exact : edge q11EdgeS001G030082F00U q11EdgeS001G030082Y = q11EdgeS001G030082F00 := by
  refine q11Edge082_exact q11EdgeS001G030082F00U q11EdgeS001G030082Y q11EdgeS001G030082F00LogArgument q11EdgeS001G030082F00AtanArgument q11EdgeS001G030082F00LogValue q11EdgeS001G030082F00AtanValue q11EdgeS001G030082F00
    q11EdgeS001G030082F00LogArgument_exact q11EdgeS001G030082F00AtanArgument_exact q11EdgeS001G030082F00LogValue_exact q11EdgeS001G030082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F00U = N3.frac (581484953343453392061) (200585915790318445000) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (200585915790318445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200585915790318444999 rfl
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (581484953343453392061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581484953343453392061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082F00LogValue.lo = N3.frac (1171255120777) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G030082F00LogValue.hi = N3.frac (585627560389) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1171255120777 : Int) * (1099511627776 : Int) = (1171255120777 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.lo) = N3.frac (1171255120777) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (585627560389 : Int) * (549755813888 : Int) = (585627560389 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.hi) = N3.frac (585627560389) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082F00AtanValue.lo = N3.frac (1680263471363) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G030082F00AtanValue.hi = N3.frac (1680263471365) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1171255120777 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (71743493001 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.lo) - (1 : Rat)) = N3.frac (71743493001) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (581484953343453392061 : Int) * (71743493001 : Int) * (220546546779552694963347128320000 : Int) = (41717761680382859982498062465061 : Int) * 200585915790318445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.lo) - (1 : Rat))) = N3.frac (41717761680382859982498062465061) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (1680263471363 : Int) * (344603979343051085880229888 : Int) = (65082689766370515685296875 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082F00AtanValue.lo) = N3.frac (65082689766370515685296875) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((41717761680382859982498062465061 : Int) * 344603979343051085880229888 + (65082689766370515685296875 : Int) * 220546546779552694963347128320000) * (220546546779552694963347128320000 : Int) = (83370683130859990021088062465061 : Int) * 220546546779552694963347128320000 * 344603979343051085880229888 := rfl
  have hBridge57 : ((q11EdgeS001G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F00AtanValue.lo)) = N3.frac (83370683130859990021088062465061) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((585627560389 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (35871746501 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.hi) - (1 : Rat)) = N3.frac (35871746501) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (581484953343453392061 : Int) * (35871746501 : Int) * (110273273389776347481673564160000 : Int) = (20858880840482172467920757928561 : Int) * 200585915790318445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.hi) - (1 : Rat))) = N3.frac (20858880840482172467920757928561) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (1680263471365 : Int) * (344603979343051085880229888 : Int) = (65082689766447982928828125 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082F00AtanValue.hi) = N3.frac (65082689766447982928828125) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((20858880840482172467920757928561 : Int) * 344603979343051085880229888 + (65082689766447982928828125 : Int) * 110273273389776347481673564160000) * (110273273389776347481673564160000 : Int) = (41685341565745527005145757928561 : Int) * 110273273389776347481673564160000 * 344603979343051085880229888 := rfl
  have hBridge77 : ((q11EdgeS001G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F00AtanValue.hi)) = N3.frac (41685341565745527005145757928561) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220546546779552694963347128320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (415635777828 : Int) * 220546546779552694963347128320000 ≤ (83370683130859990021088062465061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10198829833250497947860348174336 rfl
  have hInt80 : (83370683130859990021088062465061 : Int) * 1099511627776 < ((415635777828 : Int)+1) * 220546546779552694963347128320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210347716946302197015486780145663 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F00AtanValue.lo))) = N3.frac (415635777828) 1099511627776 := root129_rdn_cert (415635777828 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110273273389776347481673564160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((415635777832 : Int)-1) * 110273273389776347481673564160000 < (41685341565745527005145757928561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21210691747248770901678894350335 rfl
  have hInt84 : (41685341565745527005145757928561 : Int) * 1099511627776 ≤ (415635777832 : Int) * 110273273389776347481673564160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89062581642527576579994669809664 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F00AtanValue.hi))) = N3.frac (415635777832) 1099511627776 := root129_rup_cert (415635777832 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082F00.g.lo = N3.frac (103908944457) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (415635777828 : Int) * 274877906944 = (103908944457 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F00AtanValue.lo))) = q11EdgeS001G030082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082F00.g.hi = N3.frac (51954472229) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (415635777832 : Int) * 137438953472 = (51954472229 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F00AtanValue.hi))) = q11EdgeS001G030082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082F00.l.lo = N3.frac (1171255120777) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1171255120777 : Int) * 1099511627776 = (1171255120777 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.lo) = q11EdgeS001G030082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082F00.l.hi = N3.frac (585627560389) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (585627560389 : Int) * 549755813888 = (585627560389 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F00LogValue.hi) = q11EdgeS001G030082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082F00.a.lo = N3.frac (1680263471363) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1680263471363 : Int) * 1099511627776 = (1680263471363 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G030082F00AtanValue.lo = q11EdgeS001G030082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082F00.a.hi = N3.frac (1680263471365) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1680263471365 : Int) * 1099511627776 = (1680263471365 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G030082F00AtanValue.hi = q11EdgeS001G030082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082F00_exact : edge (q11EdgeS001G030082X + frequencyEdge 0) q11EdgeS001G030082Y = q11EdgeS001G030082F00 := by
  rw [q11EdgeS001G030082F00U_exact]
  exact q11EdgeS001G030082F00AtU_exact

end Li2Lean.P0.Q11Data
end
