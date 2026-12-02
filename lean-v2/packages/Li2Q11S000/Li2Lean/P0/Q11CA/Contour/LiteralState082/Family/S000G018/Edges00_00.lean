/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G018.Coordinates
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
def q11EdgeS000G018082P00U : Rat := ((17250555313323110679 : Rat) / 8001610911236605000)
def q11EdgeS000G018082P00LogArgument : Rat := ((297649240854947247493725375564883841041 : Rat) / 64025777174820692220250291926025000000)
def q11EdgeS000G018082P00AtanArgument : Rat := ((17250555313323110679 : Rat) / 259965838000000000)
theorem q11EdgeS000G018082P00U_exact : q11EdgeS000G018082X - pinnedEdge 0 = q11EdgeS000G018082P00U := by
  have hBridge1 : q11EdgeS000G018082X = N3.frac (19250958041132261929) (8001610911236605000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((19250958041132261929 : Int) * 32 - (8 : Int) * 8001610911236605000) * (8001610911236605000 : Int) = (17250555313323110679 : Int) * 8001610911236605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G018082X - pinnedEdge 0) = N3.frac (17250555313323110679) (8001610911236605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G018082P00U = N3.frac (17250555313323110679) (8001610911236605000) := rfl
  have hInt9 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17250555313323110679 : Int) * 8001610911236605000 = (17250555313323110679 : Int) * 8001610911236605000 := rfl
  have hBridge12 : (q11EdgeS000G018082X - pinnedEdge 0) = q11EdgeS000G018082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G018082P00LogArgument_exact : q11EdgeS000G018082P00U ^ 2 + q11EdgeS000G018082Y ^ 2 = q11EdgeS000G018082P00LogArgument := by
  have hBridge1 : q11EdgeS000G018082P00U = N3.frac (17250555313323110679) (8001610911236605000) := rfl
  have hInt2 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17250555313323110679 : Int) * (17250555313323110679 : Int) * (64025777174820692220250291926025000000 : Int) = (297581658618020205249725375564883841041 : Int) * 8001610911236605000 * 8001610911236605000 := rfl
  have hBridge6 : (q11EdgeS000G018082P00U * q11EdgeS000G018082P00U) = N3.frac (297581658618020205249725375564883841041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00U ^ 2) = (q11EdgeS000G018082P00U * q11EdgeS000G018082P00U) := pow_two q11EdgeS000G018082P00U
  have hBridge8 : (q11EdgeS000G018082P00U ^ 2) = N3.frac (297581658618020205249725375564883841041) (64025777174820692220250291926025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt10 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (51993167600000 : Int) * (51993167600000 : Int) * (2561031086992827688810011677041 : Int) = (2703289477081689760000000000 : Int) * 1600322182247321 * 1600322182247321 := rfl
  have hBridge14 : (q11EdgeS000G018082Y * q11EdgeS000G018082Y) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G018082Y ^ 2) = (q11EdgeS000G018082Y * q11EdgeS000G018082Y) := pow_two q11EdgeS000G018082Y
  have hBridge16 : (q11EdgeS000G018082Y ^ 2) = N3.frac (2703289477081689760000000000) (2561031086992827688810011677041) := hBridge15.trans hBridge14
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2561031086992827688810011677041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((297581658618020205249725375564883841041 : Int) * 2561031086992827688810011677041 + (2703289477081689760000000000 : Int) * 64025777174820692220250291926025000000) * (64025777174820692220250291926025000000 : Int) = (297649240854947247493725375564883841041 : Int) * 64025777174820692220250291926025000000 * 2561031086992827688810011677041 := rfl
  have hBridge21 : ((q11EdgeS000G018082P00U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = N3.frac (297649240854947247493725375564883841041) (64025777174820692220250291926025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G018082P00LogArgument = N3.frac (297649240854947247493725375564883841041) (64025777174820692220250291926025000000) := rfl
  have hInt23 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297649240854947247493725375564883841041 : Int) * 64025777174820692220250291926025000000 = (297649240854947247493725375564883841041 : Int) * 64025777174820692220250291926025000000 := rfl
  have hBridge26 : ((q11EdgeS000G018082P00U ^ 2) + (q11EdgeS000G018082Y ^ 2)) = q11EdgeS000G018082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G018082P00AtanArgument_exact : q11EdgeS000G018082P00U / q11EdgeS000G018082Y = q11EdgeS000G018082P00AtanArgument := by
  have hBridge1 : q11EdgeS000G018082P00U = N3.frac (17250555313323110679) (8001610911236605000) := rfl
  have hBridge2 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
  have hInt3 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (51993167600000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (17250555313323110679 : Int) * 1600322182247321 * (259965838000000000 : Int) = (17250555313323110679 : Int) * 8001610911236605000 * (51993167600000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G018082P00U / q11EdgeS000G018082Y) = N3.frac (17250555313323110679) (259965838000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G018082P00AtanArgument = N3.frac (17250555313323110679) (259965838000000000) := rfl
  have hInt10 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (17250555313323110679 : Int) * 259965838000000000 = (17250555313323110679 : Int) * 259965838000000000 := rfl
  have hBridge13 : (q11EdgeS000G018082P00U / q11EdgeS000G018082Y) = q11EdgeS000G018082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G018082P00LogK : Int := 2
def q11EdgeS000G018082P00LogDown : Rat := ((1277879065899 : Rat) / 1099511627776)
def q11EdgeS000G018082P00LogUp : Rat := ((319469766475 : Rat) / 274877906944)
def q11EdgeS000G018082P00LogY : Rat := ((178367438123 : Rat) / 2377390693675)
theorem q11EdgeS000G018082P00LogK_exact : logRed q11EdgeS000G018082P00LogArgument = q11EdgeS000G018082P00LogK := by
  have hBridge1 : q11EdgeS000G018082P00LogArgument = N3.frac (297649240854947247493725375564883841041) (64025777174820692220250291926025000000) := rfl
  have hInt2 : (64025777174820692220250291926025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (6176314566147610665929624763074736561 : Int) * 297649240854947247493725375564883841041 + (-28713050009147938995871028558130419075 : Int) * 64025777174820692220250291926025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G018082P00LogArgument.num = (297649240854947247493725375564883841041 : Int) ∧ q11EdgeS000G018082P00LogArgument.den = (64025777174820692220250291926025000000 : Nat) := N3.canonical hInt2 (6176314566147610665929624763074736561) (-28713050009147938995871028558130419075) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 127 ≤ 297649240854947247493725375564883841041 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (297649240854947247493725375564883841041 : Nat) < 2 ^ (127 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 297649240854947247493725375564883841041 = 127 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 125 ≤ 64025777174820692220250291926025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (64025777174820692220250291926025000000 : Nat) < 2 ^ (125 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 64025777174820692220250291926025000000 = 125 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (256103108699282768881001167704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297649240854947247493725375564883841041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (297649240854947247493725375564883841041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS000G018082P00LogArgument / pow2z (2 : Int)) = N3.frac (297649240854947247493725375564883841041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (256103108699282768881001167704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256103108699282768881001167704099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (297649240854947247493725375564883841041 : Int) * 3 ≤ (4 : Int) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131464712232289333042828544121748476877 rfl
  have hBridge42 : (q11EdgeS000G018082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (256103108699282768881001167704100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 256103108699282768881001167704099999999 rfl
  have hInt45 : (2 : Int) * 256103108699282768881001167704100000000 ≤ (297649240854947247493725375564883841041 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380741505166276204719173791286451523123 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G018082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (127 : Int) - 125 = 2 := rfl
  have he : (Nat.log2 q11EdgeS000G018082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G018082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 297649240854947247493725375564883841041 : Int) - (Nat.log2 64025777174820692220250291926025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G018082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS000G018082P00LogDown_exact : rdn (q11EdgeS000G018082P00LogArgument / pow2z q11EdgeS000G018082P00LogK) = q11EdgeS000G018082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogArgument = N3.frac (297649240854947247493725375564883841041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256103108699282768881001167704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297649240854947247493725375564883841041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (297649240854947247493725375564883841041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P00LogArgument / pow2z q11EdgeS000G018082P00LogK) = N3.frac (297649240854947247493725375564883841041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256103108699282768881001167704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277879065899 : Int) * 256103108699282768881001167704100000000 ≤ (297649240854947247493725375564883841041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244204405516646360018813134863244354816 rfl
  have hInt18 : (297649240854947247493725375564883841041 : Int) * 1099511627776 < ((1277879065899 : Int)+1) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11898703182636408862188032840855645183 rfl
  have hBridge19 : (rdn (q11EdgeS000G018082P00LogArgument / pow2z q11EdgeS000G018082P00LogK)) = N3.frac (1277879065899) 1099511627776 := root129_rdn_cert (1277879065899 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P00LogDown = N3.frac (1277879065899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277879065899 : Int) * 1099511627776 = (1277879065899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G018082P00LogArgument / pow2z q11EdgeS000G018082P00LogK)) = q11EdgeS000G018082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P00LogUp_exact : rup (q11EdgeS000G018082P00LogArgument / pow2z q11EdgeS000G018082P00LogK) = q11EdgeS000G018082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G018082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G018082P00LogK]
  have hBridge8 : pow2z q11EdgeS000G018082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogArgument = N3.frac (297649240854947247493725375564883841041) (64025777174820692220250291926025000000) := rfl
  have hInt10 : (64025777174820692220250291926025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (256103108699282768881001167704100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (297649240854947247493725375564883841041 : Int) * 1 * (256103108699282768881001167704100000000 : Int) = (297649240854947247493725375564883841041 : Int) * 64025777174820692220250291926025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P00LogArgument / pow2z q11EdgeS000G018082P00LogK) = N3.frac (297649240854947247493725375564883841041) (256103108699282768881001167704100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (256103108699282768881001167704100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277879065900 : Int)-1) * 256103108699282768881001167704100000000 < (297649240854947247493725375564883841041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244204405516646360018813134863244354815 rfl
  have hInt18 : (297649240854947247493725375564883841041 : Int) * 1099511627776 ≤ (1277879065900 : Int) * 256103108699282768881001167704100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11898703182636408862188032840855645184 rfl
  have hBridge19 : (rup (q11EdgeS000G018082P00LogArgument / pow2z q11EdgeS000G018082P00LogK)) = N3.frac (1277879065900) 1099511627776 := root129_rup_cert (1277879065900 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G018082P00LogUp = N3.frac (319469766475) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277879065900 : Int) * 274877906944 = (319469766475 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G018082P00LogArgument / pow2z q11EdgeS000G018082P00LogK)) = q11EdgeS000G018082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G018082P00LogY_exact : logCoordinate q11EdgeS000G018082P00LogDown = q11EdgeS000G018082P00LogY := by
  have hBridge1 : q11EdgeS000G018082P00LogDown = N3.frac (1277879065899) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1277879065899 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (178367438123 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G018082P00LogDown - (1 : Rat)) = N3.frac (178367438123) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1277879065899 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2377390693675 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G018082P00LogDown + (1 : Rat)) = N3.frac (2377390693675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (178367438123 : Int) * 1099511627776 * (2377390693675 : Int) = (178367438123 : Int) * 1099511627776 * (2377390693675 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G018082P00LogDown - (1 : Rat)) / (q11EdgeS000G018082P00LogDown + (1 : Rat))) = N3.frac (178367438123) (2377390693675) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G018082P00LogDown = ((q11EdgeS000G018082P00LogDown - (1 : Rat)) / (q11EdgeS000G018082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G018082P00LogDown = N3.frac (178367438123) (2377390693675) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt23 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (178367438123 : Int) * 2377390693675 = (178367438123 : Int) * 2377390693675 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G018082P00LogDown = q11EdgeS000G018082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G018082P00LogH0 : Rat := ((572081167463786543385325596408351282943416249234078591388093005000032924141371761038990868351575359276136142331921845478611716 : Rat) / 571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875)
def q11EdgeS000G018082P00LogH1 : Rat := ((33790033364722621471913451640161194664427919289123611855637640622314131564320226665428915709534592929 : Rat) / 101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875)
def q11EdgeS000G018082P00LogH2 : Rat := ((3589375198049645554206869210389280446865127050490598929256854375299471660576 : Rat) / 17874691067814078324167309369416454869263571004044672936933706285197998046875)
def q11EdgeS000G018082P00LogH3 : Rat := ((3176459925237005493013864297057877475701488874520383 : Rat) / 22137851398808849929848175064985430528001703176953125)
def q11EdgeS000G018082P00LogH4 : Rat := ((62458186100940534638930036 : Rat) / 559546664526877270815556875)
def q11EdgeS000G018082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P00LogP1 : Rat := ((31814942982562233763129 : Rat) / 5651986510372497685005625)
def q11EdgeS000G018082P00LogP2 : Rat := ((1012190596983685922557324964625758196479870641 : Rat) / 31944951513432683881454798073572049823956281640625)
def q11EdgeS000G018082P00LogP3 : Rat := ((32202786130521596538703288148874090871611514392122485293588555395689 : Rat) / 180552435028425033577447569388044998679430010141865383201350568537353515625)
def q11EdgeS000G018082P00LogP4 : Rat := ((1024529804622190497427855194457905739367314521335204108908902987901704237481323104093750881 : Rat) / 1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625)
def q11EdgeS000G018082P00LogP5 : Rat := ((32595357317990615975099983971698760918269022659768993557182085956039311817235248979653424839195828085037289066649 : Rat) / 5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625)
def q11EdgeS000G018082P00LogP6 : Rat := ((1037019434568114100464292574521099148045214695843281383528064315164701104047988175115511002894533591859289631121697793657548635359784721 : Rat) / 32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625)
theorem q11EdgeS000G018082P00LogH6_exact : hsum (q11EdgeS000G018082P00LogY ^ 2) 6 0 = q11EdgeS000G018082P00LogH6 := by
  have hBridge1 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt2 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge6 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge8 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G018082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G018082P00LogH5_exact : hsum (q11EdgeS000G018082P00LogY ^ 2) 5 1 = q11EdgeS000G018082P00LogH5 := by
  have hBridge1 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt2 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge6 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge8 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31814942982562233763129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5651986510372497685005625 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH6)) = q11EdgeS000G018082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 5 0 q11EdgeS000G018082P00LogH6 q11EdgeS000G018082P00LogH5 q11EdgeS000G018082P00LogH6_exact hBridge32
theorem q11EdgeS000G018082P00LogH4_exact : hsum (q11EdgeS000G018082P00LogY ^ 2) 4 2 = q11EdgeS000G018082P00LogH4 := by
  have hBridge1 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt2 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge6 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge8 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogH4 = N3.frac (62458186100940534638930036) (559546664526877270815556875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62171851614097474535061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31814942982562233763129 : Int) * (1 : Int) * (62171851614097474535061875 : Int) = (31814942982562233763129 : Int) * 5651986510372497685005625 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH5) = N3.frac (31814942982562233763129) (62171851614097474535061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62171851614097474535061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (559546664526877270815556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62171851614097474535061875 + (31814942982562233763129 : Int) * 9) * (559546664526877270815556875 : Int) = (62458186100940534638930036 : Int) * 9 * 62171851614097474535061875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH5)) = N3.frac (62458186100940534638930036) (559546664526877270815556875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (559546664526877270815556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (559546664526877270815556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62458186100940534638930036 : Int) * 559546664526877270815556875 = (62458186100940534638930036 : Int) * 559546664526877270815556875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH5)) = q11EdgeS000G018082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 4 1 q11EdgeS000G018082P00LogH5 q11EdgeS000G018082P00LogH4 q11EdgeS000G018082P00LogH5_exact hBridge32
theorem q11EdgeS000G018082P00LogH3_exact : hsum (q11EdgeS000G018082P00LogY ^ 2) 3 3 = q11EdgeS000G018082P00LogH3 := by
  have hBridge1 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt2 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge6 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge8 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogH3 = N3.frac (3176459925237005493013864297057877475701488874520383) (22137851398808849929848175064985430528001703176953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P00LogH4 = N3.frac (62458186100940534638930036) (559546664526877270815556875) := rfl
  have hInt19 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (559546664526877270815556875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3162550199829835704264025009283632932571671882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31814942982562233763129 : Int) * (62458186100940534638930036 : Int) * (3162550199829835704264025009283632932571671882421875 : Int) = (1987103629595684107119898253463506161402427442644 : Int) * 5651986510372497685005625 * 559546664526877270815556875 := rfl
  have hBridge23 : ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH4) = N3.frac (1987103629595684107119898253463506161402427442644) (3162550199829835704264025009283632932571671882421875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3162550199829835704264025009283632932571671882421875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22137851398808849929848175064985430528001703176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3162550199829835704264025009283632932571671882421875 + (1987103629595684107119898253463506161402427442644 : Int) * 7) * (22137851398808849929848175064985430528001703176953125 : Int) = (3176459925237005493013864297057877475701488874520383 : Int) * 7 * 3162550199829835704264025009283632932571671882421875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH4)) = N3.frac (3176459925237005493013864297057877475701488874520383) (22137851398808849929848175064985430528001703176953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22137851398808849929848175064985430528001703176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22137851398808849929848175064985430528001703176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3176459925237005493013864297057877475701488874520383 : Int) * 22137851398808849929848175064985430528001703176953125 = (3176459925237005493013864297057877475701488874520383 : Int) * 22137851398808849929848175064985430528001703176953125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH4)) = q11EdgeS000G018082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 3 2 q11EdgeS000G018082P00LogH4 q11EdgeS000G018082P00LogH3 q11EdgeS000G018082P00LogH4_exact hBridge32
theorem q11EdgeS000G018082P00LogH2_exact : hsum (q11EdgeS000G018082P00LogY ^ 2) 2 4 = q11EdgeS000G018082P00LogH2 := by
  have hBridge1 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt2 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge6 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge8 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogH2 = N3.frac (3589375198049645554206869210389280446865127050490598929256854375299471660576) (17874691067814078324167309369416454869263571004044672936933706285197998046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P00LogH3 = N3.frac (3176459925237005493013864297057877475701488874520383) (22137851398808849929848175064985430528001703176953125) := rfl
  have hInt19 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22137851398808849929848175064985430528001703176953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17874691067814078324167309369416454869263571004044672936933706285197998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31814942982562233763129 : Int) * (3176459925237005493013864297057877475701488874520383 : Int) * (17874691067814078324167309369416454869263571004044672936933706285197998046875 : Int) = (14436984486829889373407336505989473012412849681664341870113118259872051201 : Int) * 5651986510372497685005625 * 22137851398808849929848175064985430528001703176953125 := rfl
  have hBridge23 : ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH3) = N3.frac (14436984486829889373407336505989473012412849681664341870113118259872051201) (17874691067814078324167309369416454869263571004044672936933706285197998046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17874691067814078324167309369416454869263571004044672936933706285197998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17874691067814078324167309369416454869263571004044672936933706285197998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17874691067814078324167309369416454869263571004044672936933706285197998046875 + (14436984486829889373407336505989473012412849681664341870113118259872051201 : Int) * 5) * (17874691067814078324167309369416454869263571004044672936933706285197998046875 : Int) = (3589375198049645554206869210389280446865127050490598929256854375299471660576 : Int) * 5 * 17874691067814078324167309369416454869263571004044672936933706285197998046875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH3)) = N3.frac (3589375198049645554206869210389280446865127050490598929256854375299471660576) (17874691067814078324167309369416454869263571004044672936933706285197998046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17874691067814078324167309369416454869263571004044672936933706285197998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17874691067814078324167309369416454869263571004044672936933706285197998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3589375198049645554206869210389280446865127050490598929256854375299471660576 : Int) * 17874691067814078324167309369416454869263571004044672936933706285197998046875 = (3589375198049645554206869210389280446865127050490598929256854375299471660576 : Int) * 17874691067814078324167309369416454869263571004044672936933706285197998046875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH3)) = q11EdgeS000G018082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 2 3 q11EdgeS000G018082P00LogH3 q11EdgeS000G018082P00LogH2 q11EdgeS000G018082P00LogH3_exact hBridge32
theorem q11EdgeS000G018082P00LogH1_exact : hsum (q11EdgeS000G018082P00LogY ^ 2) 1 5 = q11EdgeS000G018082P00LogH1 := by
  have hBridge1 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt2 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge6 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge8 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogH1 = N3.frac (33790033364722621471913451640161194664427919289123611855637640622314131564320226665428915709534592929) (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P00LogH2 = N3.frac (3589375198049645554206869210389280446865127050490598929256854375299471660576) (17874691067814078324167309369416454869263571004044672936933706285197998046875) := rfl
  have hInt19 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17874691067814078324167309369416454869263571004044672936933706285197998046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31814942982562233763129 : Int) * (3589375198049645554206869210389280446865127050490598929256854375299471660576 : Int) * (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 : Int) = (114195767268972498837282686042572672274120187724187759174053095404463059346792067695683135071702304 : Int) * 5651986510372497685005625 * 17874691067814078324167309369416454869263571004044672936933706285197998046875 := rfl
  have hBridge23 : ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH2) = N3.frac (114195767268972498837282686042572672274120187724187759174053095404463059346792067695683135071702304) (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 + (114195767268972498837282686042572672274120187724187759174053095404463059346792067695683135071702304 : Int) * 3) * (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 : Int) = (33790033364722621471913451640161194664427919289123611855637640622314131564320226665428915709534592929 : Int) * 3 * 101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH2)) = N3.frac (33790033364722621471913451640161194664427919289123611855637640622314131564320226665428915709534592929) (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33790033364722621471913451640161194664427919289123611855637640622314131564320226665428915709534592929 : Int) * 101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 = (33790033364722621471913451640161194664427919289123611855637640622314131564320226665428915709534592929 : Int) * 101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH2)) = q11EdgeS000G018082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 1 4 q11EdgeS000G018082P00LogH2 q11EdgeS000G018082P00LogH1 q11EdgeS000G018082P00LogH2_exact hBridge32
theorem q11EdgeS000G018082P00LogH0_exact : hsum (q11EdgeS000G018082P00LogY ^ 2) 0 6 = q11EdgeS000G018082P00LogH0 := by
  have hBridge1 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt2 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge6 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge8 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G018082P00LogH0 = N3.frac (572081167463786543385325596408351282943416249234078591388093005000032924141371761038990868351575359276136142331921845478611716) (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G018082P00LogH1 = N3.frac (33790033364722621471913451640161194664427919289123611855637640622314131564320226665428915709534592929) (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875) := rfl
  have hInt19 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31814942982562233763129 : Int) * (33790033364722621471913451640161194664427919289123611855637640622314131564320226665428915709534592929 : Int) * (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 : Int) = (1075027984877525709989397843595970506433620061496703309352906206505974601992597068547700304419841498320937153565674824314841 : Int) * 5651986510372497685005625 * 101027512792360946919228506862355865976461397304198272289390762580729005514920303793199697723388671875 := rfl
  have hBridge23 : ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH1) = N3.frac (1075027984877525709989397843595970506433620061496703309352906206505974601992597068547700304419841498320937153565674824314841) (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 + (1075027984877525709989397843595970506433620061496703309352906206505974601992597068547700304419841498320937153565674824314841 : Int) * 1) * (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 : Int) = (572081167463786543385325596408351282943416249234078591388093005000032924141371761038990868351575359276136142331921845478611716 : Int) * 1 * 571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH1)) = N3.frac (572081167463786543385325596408351282943416249234078591388093005000032924141371761038990868351575359276136142331921845478611716) (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (572081167463786543385325596408351282943416249234078591388093005000032924141371761038990868351575359276136142331921845478611716 : Int) * 571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 = (572081167463786543385325596408351282943416249234078591388093005000032924141371761038990868351575359276136142331921845478611716 : Int) * 571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G018082P00LogY ^ 2) * q11EdgeS000G018082P00LogH1)) = q11EdgeS000G018082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 0 5 q11EdgeS000G018082P00LogH1 q11EdgeS000G018082P00LogH0 q11EdgeS000G018082P00LogH1_exact hBridge32
theorem q11EdgeS000G018082P00LogP0_exact : (q11EdgeS000G018082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P00LogP0 := by
  have hBridge1 : q11EdgeS000G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G018082P00LogP1_exact : (q11EdgeS000G018082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P00LogP1 := by
  have hBridge1 : q11EdgeS000G018082P00LogP1 = N3.frac (31814942982562233763129) (5651986510372497685005625) := rfl
  have hBridge2 : q11EdgeS000G018082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt4 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge8 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge10 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31814942982562233763129 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 1 * 5651986510372497685005625 := rfl
  have hBridge15 : (q11EdgeS000G018082P00LogP0 * (q11EdgeS000G018082P00LogY ^ 2)) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31814942982562233763129 : Int) * 5651986510372497685005625 = (31814942982562233763129 : Int) * 5651986510372497685005625 := rfl
  have hBridge19 : (q11EdgeS000G018082P00LogP0 * (q11EdgeS000G018082P00LogY ^ 2)) = q11EdgeS000G018082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 0 q11EdgeS000G018082P00LogP0 q11EdgeS000G018082P00LogP1 q11EdgeS000G018082P00LogP0_exact hBridge19
theorem q11EdgeS000G018082P00LogP2_exact : (q11EdgeS000G018082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P00LogP2 := by
  have hBridge1 : q11EdgeS000G018082P00LogP2 = N3.frac (1012190596983685922557324964625758196479870641) (31944951513432683881454798073572049823956281640625) := rfl
  have hBridge2 : q11EdgeS000G018082P00LogP1 = N3.frac (31814942982562233763129) (5651986510372497685005625) := rfl
  have hBridge3 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt4 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge8 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge10 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge9.trans hBridge8
  have hInt11 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (31944951513432683881454798073572049823956281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31814942982562233763129 : Int) * (31814942982562233763129 : Int) * (31944951513432683881454798073572049823956281640625 : Int) = (1012190596983685922557324964625758196479870641 : Int) * 5651986510372497685005625 * 5651986510372497685005625 := rfl
  have hBridge15 : (q11EdgeS000G018082P00LogP1 * (q11EdgeS000G018082P00LogY ^ 2)) = N3.frac (1012190596983685922557324964625758196479870641) (31944951513432683881454798073572049823956281640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (31944951513432683881454798073572049823956281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (31944951513432683881454798073572049823956281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012190596983685922557324964625758196479870641 : Int) * 31944951513432683881454798073572049823956281640625 = (1012190596983685922557324964625758196479870641 : Int) * 31944951513432683881454798073572049823956281640625 := rfl
  have hBridge19 : (q11EdgeS000G018082P00LogP1 * (q11EdgeS000G018082P00LogY ^ 2)) = q11EdgeS000G018082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 1 q11EdgeS000G018082P00LogP1 q11EdgeS000G018082P00LogP2 q11EdgeS000G018082P00LogP1_exact hBridge19
theorem q11EdgeS000G018082P00LogP3_exact : (q11EdgeS000G018082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P00LogP3 := by
  have hBridge1 : q11EdgeS000G018082P00LogP3 = N3.frac (32202786130521596538703288148874090871611514392122485293588555395689) (180552435028425033577447569388044998679430010141865383201350568537353515625) := rfl
  have hBridge2 : q11EdgeS000G018082P00LogP2 = N3.frac (1012190596983685922557324964625758196479870641) (31944951513432683881454798073572049823956281640625) := rfl
  have hBridge3 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt4 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge8 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge10 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge9.trans hBridge8
  have hInt11 : (31944951513432683881454798073572049823956281640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (180552435028425033577447569388044998679430010141865383201350568537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1012190596983685922557324964625758196479870641 : Int) * (31814942982562233763129 : Int) * (180552435028425033577447569388044998679430010141865383201350568537353515625 : Int) = (32202786130521596538703288148874090871611514392122485293588555395689 : Int) * 31944951513432683881454798073572049823956281640625 * 5651986510372497685005625 := rfl
  have hBridge15 : (q11EdgeS000G018082P00LogP2 * (q11EdgeS000G018082P00LogY ^ 2)) = N3.frac (32202786130521596538703288148874090871611514392122485293588555395689) (180552435028425033577447569388044998679430010141865383201350568537353515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (180552435028425033577447569388044998679430010141865383201350568537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (180552435028425033577447569388044998679430010141865383201350568537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32202786130521596538703288148874090871611514392122485293588555395689 : Int) * 180552435028425033577447569388044998679430010141865383201350568537353515625 = (32202786130521596538703288148874090871611514392122485293588555395689 : Int) * 180552435028425033577447569388044998679430010141865383201350568537353515625 := rfl
  have hBridge19 : (q11EdgeS000G018082P00LogP2 * (q11EdgeS000G018082P00LogY ^ 2)) = q11EdgeS000G018082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 2 q11EdgeS000G018082P00LogP2 q11EdgeS000G018082P00LogP3 q11EdgeS000G018082P00LogP2_exact hBridge19
theorem q11EdgeS000G018082P00LogP4_exact : (q11EdgeS000G018082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P00LogP4 := by
  have hBridge1 : q11EdgeS000G018082P00LogP4 = N3.frac (1024529804622190497427855194457905739367314521335204108908902987901704237481323104093750881) (1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625) := rfl
  have hBridge2 : q11EdgeS000G018082P00LogP3 = N3.frac (32202786130521596538703288148874090871611514392122485293588555395689) (180552435028425033577447569388044998679430010141865383201350568537353515625) := rfl
  have hBridge3 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt4 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge8 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge10 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge9.trans hBridge8
  have hInt11 : (180552435028425033577447569388044998679430010141865383201350568537353515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32202786130521596538703288148874090871611514392122485293588555395689 : Int) * (31814942982562233763129 : Int) * (1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625 : Int) = (1024529804622190497427855194457905739367314521335204108908902987901704237481323104093750881 : Int) * 180552435028425033577447569388044998679430010141865383201350568537353515625 * 5651986510372497685005625 := rfl
  have hBridge15 : (q11EdgeS000G018082P00LogP3 * (q11EdgeS000G018082P00LogY ^ 2)) = N3.frac (1024529804622190497427855194457905739367314521335204108908902987901704237481323104093750881) (1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1024529804622190497427855194457905739367314521335204108908902987901704237481323104093750881 : Int) * 1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625 = (1024529804622190497427855194457905739367314521335204108908902987901704237481323104093750881 : Int) * 1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625 := rfl
  have hBridge19 : (q11EdgeS000G018082P00LogP3 * (q11EdgeS000G018082P00LogY ^ 2)) = q11EdgeS000G018082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 3 q11EdgeS000G018082P00LogP3 q11EdgeS000G018082P00LogP4 q11EdgeS000G018082P00LogP3_exact hBridge19
theorem q11EdgeS000G018082P00LogP5_exact : (q11EdgeS000G018082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P00LogP5 := by
  have hBridge1 : q11EdgeS000G018082P00LogP5 = N3.frac (32595357317990615975099983971698760918269022659768993557182085956039311817235248979653424839195828085037289066649) (5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625) := rfl
  have hBridge2 : q11EdgeS000G018082P00LogP4 = N3.frac (1024529804622190497427855194457905739367314521335204108908902987901704237481323104093750881) (1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625) := rfl
  have hBridge3 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt4 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge8 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge10 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge9.trans hBridge8
  have hInt11 : (1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1024529804622190497427855194457905739367314521335204108908902987901704237481323104093750881 : Int) * (31814942982562233763129 : Int) * (5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625 : Int) = (32595357317990615975099983971698760918269022659768993557182085956039311817235248979653424839195828085037289066649 : Int) * 1020479927195565120396247544064200666428903003072709821104957197785141469847679836294946441650390625 * 5651986510372497685005625 := rfl
  have hBridge15 : (q11EdgeS000G018082P00LogP4 * (q11EdgeS000G018082P00LogY ^ 2)) = N3.frac (32595357317990615975099983971698760918269022659768993557182085956039311817235248979653424839195828085037289066649) (5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32595357317990615975099983971698760918269022659768993557182085956039311817235248979653424839195828085037289066649 : Int) * 5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625 = (32595357317990615975099983971698760918269022659768993557182085956039311817235248979653424839195828085037289066649 : Int) * 5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625 := rfl
  have hBridge19 : (q11EdgeS000G018082P00LogP4 * (q11EdgeS000G018082P00LogY ^ 2)) = q11EdgeS000G018082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 4 q11EdgeS000G018082P00LogP4 q11EdgeS000G018082P00LogP5 q11EdgeS000G018082P00LogP4_exact hBridge19
theorem q11EdgeS000G018082P00LogP6_exact : (q11EdgeS000G018082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P00LogP6 := by
  have hBridge1 : q11EdgeS000G018082P00LogP6 = N3.frac (1037019434568114100464292574521099148045214695843281383528064315164701104047988175115511002894533591859289631121697793657548635359784721) (32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625) := rfl
  have hBridge2 : q11EdgeS000G018082P00LogP5 = N3.frac (32595357317990615975099983971698760918269022659768993557182085956039311817235248979653424839195828085037289066649) (5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625) := rfl
  have hBridge3 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hInt4 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge8 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge10 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge9.trans hBridge8
  have hInt11 : (5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32595357317990615975099983971698760918269022659768993557182085956039311817235248979653424839195828085037289066649 : Int) * (31814942982562233763129 : Int) * (32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625 : Int) = (1037019434568114100464292574521099148045214695843281383528064315164701104047988175115511002894533591859289631121697793657548635359784721 : Int) * 5767738782615242602781173722876316287242248779521029172512526250439666156963425898691345131789449674523385910892486572265625 * 5651986510372497685005625 := rfl
  have hBridge15 : (q11EdgeS000G018082P00LogP5 * (q11EdgeS000G018082P00LogY ^ 2)) = N3.frac (1037019434568114100464292574521099148045214695843281383528064315164701104047988175115511002894533591859289631121697793657548635359784721) (32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1037019434568114100464292574521099148045214695843281383528064315164701104047988175115511002894533591859289631121697793657548635359784721 : Int) * 32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625 = (1037019434568114100464292574521099148045214695843281383528064315164701104047988175115511002894533591859289631121697793657548635359784721 : Int) * 32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625 := rfl
  have hBridge19 : (q11EdgeS000G018082P00LogP5 * (q11EdgeS000G018082P00LogY ^ 2)) = q11EdgeS000G018082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00LogY ^ 2) 5 q11EdgeS000G018082P00LogP5 q11EdgeS000G018082P00LogP6 q11EdgeS000G018082P00LogP5_exact hBridge19
def q11EdgeS000G018082P00LogPositive : QI := ⟨((422385632239 : Rat) / 274877906944), ((844771264479 : Rat) / 549755813888)⟩
theorem q11EdgeS000G018082P00LogPositive_exact : logPos q11EdgeS000G018082P00LogArgument q11EdgeS000G018082P00LogK = q11EdgeS000G018082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G018082P00LogArgument q11EdgeS000G018082P00LogK q11EdgeS000G018082P00LogDown q11EdgeS000G018082P00LogUp q11EdgeS000G018082P00LogY q11EdgeS000G018082P00LogH0 q11EdgeS000G018082P00LogP6 q11EdgeS000G018082P00LogPositive
    q11EdgeS000G018082P00LogDown_exact q11EdgeS000G018082P00LogUp_exact q11EdgeS000G018082P00LogY_exact q11EdgeS000G018082P00LogH0_exact q11EdgeS000G018082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P00LogDown = N3.frac (1277879065899) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G018082P00LogUp = N3.frac (319469766475) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G018082P00LogY = N3.frac (178367438123) (2377390693675) := rfl
  have hBridge7 : q11EdgeS000G018082P00LogH0 = N3.frac (572081167463786543385325596408351282943416249234078591388093005000032924141371761038990868351575359276136142331921845478611716) (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875) := rfl
  have hBridge8 : q11EdgeS000G018082P00LogP6 = N3.frac (1037019434568114100464292574521099148045214695843281383528064315164701104047988175115511002894533591859289631121697793657548635359784721) (32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1277879065899 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1277879065898 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G018082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2377390693675 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2377390693674 rfl
  have hInt15 : (0 : Int) * 2377390693675 ≤ (178367438123 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178367438123 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G018082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (178367438123 : Int) * (572081167463786543385325596408351282943416249234078591388093005000032924141371761038990868351575359276136142331921845478611716 : Int) * (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 : Int) = (102040652238930547120562118263574668500857463145492259292334679748312502209748880491461745901061656905257707437912990701078242573572849068 : Int) * 2377390693675 * 571006139478909017675336198564755312436982629172581888078740098793526949539379163970443168047155517777815205178356170654296875 := rfl
  have hBridge21 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0) = N3.frac (102040652238930547120562118263574668500857463145492259292334679748312502209748880491461745901061656905257707437912990701078242573572849068) (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (102040652238930547120562118263574668500857463145492259292334679748312502209748880491461745901061656905257707437912990701078242573572849068 : Int) * (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 : Int) = (204081304477861094241124236527149337001714926290984518584669359496625004419497760982923491802123313810515414875825981402156485147145698136 : Int) * 1 * 1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) = N3.frac (204081304477861094241124236527149337001714926290984518584669359496625004419497760982923491802123313810515414875825981402156485147145698136) (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (77500991420124151497917909217518395409030691373845482374198916780240173256537209005852880638954139904445745217388194713932349461741605127485732734203338623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (178367438123 : Int) * (1037019434568114100464292574521099148045214695843281383528064315164701104047988175115511002894533591859289631121697793657548635359784721 : Int) * (77500991420124151497917909217518395409030691373845482374198916780240173256537209005852880638954139904445745217388194713932349461741605127485732734203338623046875 : Int) = (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683 : Int) * 2377390693675 * 32599181794693643055537822009564990566981378664433533128038657598469062138946714578588555237692631582537796575438676551389714214530050754547119140625 := rfl
  have hBridge31 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) = N3.frac (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683) (77500991420124151497917909217518395409030691373845482374198916780240173256537209005852880638954139904445745217388194713932349461741605127485732734203338623046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2377390693675 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (178367438123 : Int) * (178367438123 : Int) * (5651986510372497685005625 : Int) = (31814942982562233763129 : Int) * 2377390693675 * 2377390693675 := rfl
  have hBridge36 : (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) = N3.frac (31814942982562233763129) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G018082P00LogY ^ 2) = (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogY) := pow_two q11EdgeS000G018082P00LogY
  have hBridge38 : (q11EdgeS000G018082P00LogY ^ 2) = N3.frac (31814942982562233763129) (5651986510372497685005625) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5651986510372497685005625 - (31814942982562233763129 : Int) * 1) * (5651986510372497685005625 : Int) = (5620171567389935451242496 : Int) * 1 * 5651986510372497685005625 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2)) = N3.frac (5620171567389935451242496) (5651986510372497685005625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (77500991420124151497917909217518395409030691373845482374198916780240173256537209005852880638954139904445745217388194713932349461741605127485732734203338623046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5651986510372497685005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (77064739560959542141180160036130646338841757090267911031261439268231594360800618889611734883079799870321008230714467498307331005298476318720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5620171567389935451242496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683 : Int) * 5651986510372497685005625 * (77064739560959542141180160036130646338841757090267911031261439268231594360800618889611734883079799870321008230714467498307331005298476318720000000000000000000000 : Int) = (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683 : Int) * 77500991420124151497917909217518395409030691373845482374198916780240173256537209005852880638954139904445745217388194713932349461741605127485732734203338623046875 * (5620171567389935451242496 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))) = N3.frac (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683) (77064739560959542141180160036130646338841757090267911031261439268231594360800618889611734883079799870321008230714467498307331005298476318720000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (77064739560959542141180160036130646338841757090267911031261439268231594360800618889611734883079799870321008230714467498307331005298476318720000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683 : Int) * (38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000 : Int) = (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683 : Int) * 1 * 77064739560959542141180160036130646338841757090267911031261439268231594360800618889611734883079799870321008230714467498307331005298476318720000000000000000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2)))) = N3.frac (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683) (38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS000G018082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G018082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G018082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G018082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((319469766475 : Int) * 1099511627776 - (1277879065899 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G018082P00LogUp - q11EdgeS000G018082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277879065899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1277879065899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1277879065899 : Int) = (1 : Int) * 1099511627776 * (1277879065899 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G018082P00LogUp - q11EdgeS000G018082P00LogDown) / q11EdgeS000G018082P00LogDown) = N3.frac (1) (1277879065899) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((204081304477861094241124236527149337001714926290984518584669359496625004419497760982923491802123313810515414875825981402156485147145698136 : Int) * 38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000 - (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683 : Int) * 1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625) * (1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 : Int) = (191161990810381102370373330266444437706838485654400362700830067232540235328444793190419909522038304568517506975102011453620327682422644102679792700063713337348037 : Int) * 1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 * 38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) = N3.frac (191161990810381102370373330266444437706838485654400362700830067232540235328444793190419909522038304568517506975102011453620327682422644102679792700063713337348037) (1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G018082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((191161990810381102370373330266444437706838485654400362700830067232540235328444793190419909522038304568517506975102011453620327682422644102679792700063713337348037 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000) * (1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 : Int) = (1953929820070145379909495975102040661707340440535504440579782725172823179164241800906393636422441622657380399378575258150654844719343290073261585244766191147093957 : Int) * 1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) + ((q11EdgeS000G018082P00LogK : Rat) * L2.lo)) = N3.frac (1953929820070145379909495975102040661707340440535504440579782725172823179164241800906393636422441622657380399378575258150654844719343290073261585244766191147093957) (1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((204081304477861094241124236527149337001714926290984518584669359496625004419497760982923491802123313810515414875825981402156485147145698136 : Int) * 38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000 + (184970499827676539043368511356860518646902848667076757481719843169104194730069315647551597186316394340906779801834926292918428069399491065568318683 : Int) * 1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625) * (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Int) = (38232398162078662084672391383604260005717607689726211657768418859706805767618790813454418819374208594786360771425702260217449757511595343786474613294808169276223 : Int) * 1357504682028447312563380361044701171641199487492529746190257136490781065165231352360533450480791651520403885164934628648035526275634765625 * 38532369780479771070590080018065323169420878545133955515630719634115797180400309444805867441539899935160504115357233749153665502649238159360000000000000000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) = N3.frac (38232398162078662084672391383604260005717607689726211657768418859706805767618790813454418819374208594786360771425702260217449757511595343786474613294808169276223) (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277879065899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((38232398162078662084672391383604260005717607689726211657768418859706805767618790813454418819374208594786360771425702260217449757511595343786474613294808169276223 : Int) * 1277879065899 + (1 : Int) * 254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000) * (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Int) = (38232398162277674375692476636694182005176446351743639606824158637556639068783454719771413839992016588674071853903610343024736671082452893610474613294808169276223 : Int) * 254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 * 1277879065899 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) + ((q11EdgeS000G018082P00LogUp - q11EdgeS000G018082P00LogDown) / q11EdgeS000G018082P00LogDown)) = N3.frac (38232398162277674375692476636694182005176446351743639606824158637556639068783454719771413839992016588674071853903610343024736671082452893610474613294808169276223) (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G018082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((38232398162277674375692476636694182005176446351743639606824158637556639068783454719771413839992016588674071853903610343024736671082452893610474613294808169276223 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000) * (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Int) = (390785964014230529884025632884915759783408626384202917448451045822408996048749181762136487742853964291118087784826586361575758732789297573215661506870273674928959 : Int) * 254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) + ((q11EdgeS000G018082P00LogUp - q11EdgeS000G018082P00LogDown) / q11EdgeS000G018082P00LogDown)) + ((q11EdgeS000G018082P00LogK : Rat) * L2.hi)) = N3.frac (390785964014230529884025632884915759783408626384202917448451045822408996048749181762136487742853964291118087784826586361575758732789297573215661506870273674928959) (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1689542528956 : Int) * 1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 ≤ (1953929820070145379909495975102040661707340440535504440579782725172823179164241800906393636422441622657380399378575258150654844719343290073261585244766191147093957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1267422904301031309524982608842550458918229324164249096311234197222861565315419392308116931152553615433554173799847603597129742324700785793778212672837313082949632 rfl
  have hInt114 : (1953929820070145379909495975102040661707340440535504440579782725172823179164241800906393636422441622657380399378575258150654844719343290073261585244766191147093957 : Int) * 1099511627776 < ((1689542528956 : Int)+1) * 1271568202755832445329472640596155664590888991989420532015813747925821306953210211678593625570816697860296635806788713722070961587424859258880000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4145298454801135804490031753605205672659667825171435704579550702959741637790819370476694418263082426742462006941110124941219262724073465101787327162686917050367 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) + ((q11EdgeS000G018082P00LogK : Rat) * L2.lo))) = N3.frac (1689542528956) 1099511627776 := root129_rdn_cert (1689542528956 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1689542528958 : Int)-1) * 254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 < (390785964014230529884025632884915759783408626384202917448451045822408996048749181762136487742853964291118087784826586361575758732789297573215661506870273674928959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 220671848157906457008404779105087132123554885838893004670351024985815186217107640025397109827956890690941322107031611065287607266416130237927615587741191251165183 rfl
  have hInt118 : (390785964014230529884025632884915759783408626384202917448451045822408996048749181762136487742853964291118087784826586361575758732789297573215661506870273674928959 : Int) * 1099511627776 ≤ (1689542528958 : Int) * 254313640551166489065894528119231132918177798397884106403162749585164261390642042335718725114163339572059327161357742744414192317484971851776000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33641792393260032057489749014144000794622912558991101732811724599349075173534402310321615286206448881118005054326131679126585051068841613848384412258808748834816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) + ((q11EdgeS000G018082P00LogUp - q11EdgeS000G018082P00LogDown) / q11EdgeS000G018082P00LogDown)) + ((q11EdgeS000G018082P00LogK : Rat) * L2.hi))) = N3.frac (1689542528958) 1099511627776 := root129_rup_cert (1689542528958 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G018082P00LogPositive.lo = N3.frac (422385632239) (274877906944) := rfl
  have hBridge121 : q11EdgeS000G018082P00LogPositive.hi = N3.frac (844771264479) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1689542528956 : Int) * 274877906944 = (422385632239 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) - ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) + ((q11EdgeS000G018082P00LogK : Rat) * L2.lo))) = q11EdgeS000G018082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1689542528958 : Int) * 549755813888 = (844771264479 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogH0)) + ((2 : Rat) * ((q11EdgeS000G018082P00LogY * q11EdgeS000G018082P00LogP6) / ((1 : Rat) - (q11EdgeS000G018082P00LogY ^ 2))))) + ((q11EdgeS000G018082P00LogUp - q11EdgeS000G018082P00LogDown) / q11EdgeS000G018082P00LogDown)) + ((q11EdgeS000G018082P00LogK : Rat) * L2.hi))) = q11EdgeS000G018082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G018082P00LogValue : QI := ⟨((422385632239 : Rat) / 274877906944), ((844771264479 : Rat) / 549755813888)⟩
theorem q11EdgeS000G018082P00LogValue_exact : logI q11EdgeS000G018082P00LogArgument = q11EdgeS000G018082P00LogValue := by
  refine q11LogI082_exact q11EdgeS000G018082P00LogArgument q11EdgeS000G018082P00LogK q11EdgeS000G018082P00LogPositive q11EdgeS000G018082P00LogValue q11EdgeS000G018082P00LogK_exact q11EdgeS000G018082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P00LogArgument = N3.frac (297649240854947247493725375564883841041) (64025777174820692220250291926025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (64025777174820692220250291926025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64025777174820692220250291926024999999 rfl
  have hInt7 : (0 : Int) * 64025777174820692220250291926025000000 < (297649240854947247493725375564883841041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297649240854947247493725375564883841040 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G018082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P00LogPositive.lo = N3.frac (422385632239) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G018082P00LogPositive.hi = N3.frac (844771264479) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G018082P00LogValue.lo = N3.frac (422385632239) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G018082P00LogValue.hi = N3.frac (844771264479) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (422385632239 : Int) * 274877906944 = (422385632239 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G018082P00LogPositive.lo = q11EdgeS000G018082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (844771264479 : Int) * 549755813888 = (844771264479 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G018082P00LogPositive.hi = q11EdgeS000G018082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G018082P00AtanMagnitude : Rat := ((17250555313323110679 : Rat) / 259965838000000000)
def q11EdgeS000G018082P00AtanReduced : Rat := ((259965838000000000 : Rat) / 17250555313323110679)
def q11EdgeS000G018082P00AtanRatio : Rat := ((259965838000000000 : Rat) / 17250555313323110679)
def q11EdgeS000G018082P00AtanDown : Rat := ((8284819141 : Rat) / 549755813888)
def q11EdgeS000G018082P00AtanUp : Rat := ((16569638283 : Rat) / 1099511627776)
def q11EdgeS000G018082P00AtanIndex : Nat := 0
theorem q11EdgeS000G018082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G018082P00AtanArgument = q11EdgeS000G018082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G018082P00AtanArgument = N3.frac (17250555313323110679) (259965838000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (0 : Int) * 259965838000000000 ≤ (17250555313323110679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17250555313323110679 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G018082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G018082P00AtanMagnitude = N3.frac (17250555313323110679) (259965838000000000) := rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (17250555313323110679 : Int) * 259965838000000000 = (17250555313323110679 : Int) * 259965838000000000 := rfl
  have hBridge11 : q11EdgeS000G018082P00AtanArgument = q11EdgeS000G018082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G018082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G018082P00AtanMagnitude = q11EdgeS000G018082P00AtanReduced := by
  have hBridge1 : q11EdgeS000G018082P00AtanMagnitude = N3.frac (17250555313323110679) (259965838000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt5 : (1 : Int) * 259965838000000000 < (17250555313323110679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16990589475323110678 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (259965838000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 259965838000000000 * (17250555313323110679 : Int) = (259965838000000000 : Int) * 1 * (17250555313323110679 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G018082P00AtanMagnitude) = N3.frac (259965838000000000) (17250555313323110679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G018082P00AtanReduced = N3.frac (259965838000000000) (17250555313323110679) := rfl
  have hInt14 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (259965838000000000 : Int) * 17250555313323110679 = (259965838000000000 : Int) * 17250555313323110679 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G018082P00AtanMagnitude) = q11EdgeS000G018082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G018082P00AtanIndex_exact : atIdx q11EdgeS000G018082P00AtanReduced = q11EdgeS000G018082P00AtanIndex := by
  have hBridge1 : q11EdgeS000G018082P00AtanReduced = N3.frac (259965838000000000) (17250555313323110679) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (17250555313323110679 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17250555313323110678 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (259965838000000000 : Int) * 8 < (1 : Int) * 17250555313323110679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15170828609323110678 rfl
  have hBridge13 : q11EdgeS000G018082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G018082P00AtanIndex]
theorem q11EdgeS000G018082P00AtanRatio_exact : (q11EdgeS000G018082P00AtanReduced - (q11EdgeS000G018082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G018082P00AtanReduced * ((q11EdgeS000G018082P00AtanIndex : Rat) / 4)) = q11EdgeS000G018082P00AtanRatio := by
  have hBridge1 : q11EdgeS000G018082P00AtanReduced = N3.frac (259965838000000000) (17250555313323110679) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G018082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G018082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G018082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G018082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((259965838000000000 : Int) * 1 - (0 : Int) * 17250555313323110679) * (17250555313323110679 : Int) = (259965838000000000 : Int) * 17250555313323110679 * 1 := rfl
  have hBridge16 : (q11EdgeS000G018082P00AtanReduced - ((q11EdgeS000G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (259965838000000000) (17250555313323110679) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (259965838000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 17250555313323110679 * 1 := rfl
  have hBridge22 : (q11EdgeS000G018082P00AtanReduced * ((q11EdgeS000G018082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G018082P00AtanReduced * ((q11EdgeS000G018082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (259965838000000000 : Int) * 1 * (17250555313323110679 : Int) = (259965838000000000 : Int) * 17250555313323110679 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P00AtanReduced - ((q11EdgeS000G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P00AtanReduced * ((q11EdgeS000G018082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (259965838000000000) (17250555313323110679) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G018082P00AtanRatio = N3.frac (259965838000000000) (17250555313323110679) := rfl
  have hInt35 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (17250555313323110679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (259965838000000000 : Int) * 17250555313323110679 = (259965838000000000 : Int) * 17250555313323110679 := rfl
  have hBridge38 : ((q11EdgeS000G018082P00AtanReduced - ((q11EdgeS000G018082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G018082P00AtanReduced * ((q11EdgeS000G018082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G018082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G018082P00AtanDown_exact : rdn q11EdgeS000G018082P00AtanRatio = q11EdgeS000G018082P00AtanDown := by
  have hBridge1 : q11EdgeS000G018082P00AtanRatio = N3.frac (259965838000000000) (17250555313323110679) := rfl
  have hInt2 : 0 < (17250555313323110679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (16569638282 : Int) * 17250555313323110679 ≤ (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134796945918586522 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 < ((16569638282 : Int)+1) * 17250555313323110679 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17115758367404524156 rfl
  have hBridge5 : (rdn q11EdgeS000G018082P00AtanRatio) = N3.frac (16569638282) 1099511627776 := root129_rdn_cert (16569638282 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16569638282 : Int) * 549755813888 = (8284819141 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G018082P00AtanRatio) = q11EdgeS000G018082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G018082P00AtanUp_exact : rup q11EdgeS000G018082P00AtanRatio = q11EdgeS000G018082P00AtanUp := by
  have hBridge1 : q11EdgeS000G018082P00AtanRatio = N3.frac (259965838000000000) (17250555313323110679) := rfl
  have hInt2 : 0 < (17250555313323110679 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((16569638283 : Int)-1) * 17250555313323110679 < (259965838000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134796945918586521 rfl
  have hInt4 : (259965838000000000 : Int) * 1099511627776 ≤ (16569638283 : Int) * 17250555313323110679 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17115758367404524157 rfl
  have hBridge5 : (rup q11EdgeS000G018082P00AtanRatio) = N3.frac (16569638283) 1099511627776 := root129_rup_cert (16569638283 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G018082P00AtanUp = N3.frac (16569638283) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (16569638283 : Int) * 1099511627776 = (16569638283 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G018082P00AtanRatio) = q11EdgeS000G018082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G018082P00AtanH0 : Rat := ((8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS000G018082P00AtanH1 : Rat := ((9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS000G018082P00AtanH2 : Rat := ((19128537929703753707959305577037389034914598386683745657148122605006033517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS000G018082P00AtanH3 : Rat := ((9041444341160025613089896813329355389433369078479 : Rat) / (693 * 2 ^ 156))
def q11EdgeS000G018082P00AtanH4 : Rat := ((3323928259886438510641055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G018082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G018082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G018082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G018082P00AtanP1 : Rat := ((68638228199079977881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G018082P00AtanP2 : Rat := ((4711206370308977863694907329099449250161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G018082P00AtanP3 : Rat := ((323368857938226913049181579933699816316442899079333915688841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G018082P00AtanP4 : Rat := ((22195465463639893859352345611079492074239720734759526638496756813295585158525921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G018082P00AtanP5 : Rat := ((1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G018082P00AtanP6 : Rat := ((104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G018082P00AtanH6_exact : hsum (-q11EdgeS000G018082P00AtanDown ^ 2) 6 0 = q11EdgeS000G018082P00AtanH6 := by
  have hBridge1 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge8 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (-68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G018082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G018082P00AtanH5_exact : hsum (-q11EdgeS000G018082P00AtanDown ^ 2) 5 1 = q11EdgeS000G018082P00AtanH5 := by
  have hBridge1 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge8 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (-68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-68638228199079977881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH6)) = q11EdgeS000G018082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P00AtanDown ^ 2) 5 0 q11EdgeS000G018082P00AtanH6 q11EdgeS000G018082P00AtanH5 q11EdgeS000G018082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e8907c1798e8d9ce : q11EdgeS000G018082P00AtanH4 = N3.frac (3323928259886438510641055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanH4_exact : hsum (-q11EdgeS000G018082P00AtanDown ^ 2) 4 2 = q11EdgeS000G018082P00AtanH4 := by
  have hBridge1 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge8 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (-68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P00AtanH4 = N3.frac (3323928259886438510641055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8907c1798e8d9ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-68638228199079977881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-68638228199079977881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH5) = N3.frac (-68638228199079977881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-68638228199079977881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323928259886438510641055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH5)) = N3.frac (3323928259886438510641055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323928259886438510641055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323928259886438510641055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH5)) = q11EdgeS000G018082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P00AtanDown ^ 2) 4 1 q11EdgeS000G018082P00AtanH5 q11EdgeS000G018082P00AtanH4 q11EdgeS000G018082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6e8fa98733b8088e : q11EdgeS000G018082P00AtanH3 = N3.frac (9041444341160025613089896813329355389433369078479) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanH3_exact : hsum (-q11EdgeS000G018082P00AtanDown ^ 2) 3 3 = q11EdgeS000G018082P00AtanH3 := by
  have hBridge1 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge8 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (-68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P00AtanH3 = N3.frac (9041444341160025613089896813329355389433369078479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e8fa98733b8088e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P00AtanH4 = N3.frac (3323928259886438510641055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e8907c1798e8d9ce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-68638228199079977881 : Int) * (3323928259886438510641055 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-228148546419456185057584157520827812530504455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH4) = N3.frac (-228148546419456185057584157520827812530504455) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-228148546419456185057584157520827812530504455 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041444341160025613089896813329355389433369078479 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH4)) = N3.frac (9041444341160025613089896813329355389433369078479) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041444341160025613089896813329355389433369078479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041444341160025613089896813329355389433369078479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH4)) = q11EdgeS000G018082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P00AtanDown ^ 2) 3 2 q11EdgeS000G018082P00AtanH4 q11EdgeS000G018082P00AtanH3 q11EdgeS000G018082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2974630bee29c64 : q11EdgeS000G018082P00AtanH2 = N3.frac (19128537929703753707959305577037389034914598386683745657148122605006033517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanH2_exact : hsum (-q11EdgeS000G018082P00AtanDown ^ 2) 2 4 = q11EdgeS000G018082P00AtanH2 := by
  have hBridge1 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge8 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (-68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P00AtanH2 = N3.frac (19128537929703753707959305577037389034914598386683745657148122605006033517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f2974630bee29c64
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P00AtanH3 = N3.frac (9041444341160025613089896813329355389433369078479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6e8fa98733b8088e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-68638228199079977881 : Int) * (9041444341160025613089896813329355389433369078479 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-620588719937822161967534638905103855975136834513174752478908673122999 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH3) = N3.frac (-620588719937822161967534638905103855975136834513174752478908673122999) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-620588719937822161967534638905103855975136834513174752478908673122999 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19128537929703753707959305577037389034914598386683745657148122605006033517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH3)) = N3.frac (19128537929703753707959305577037389034914598386683745657148122605006033517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19128537929703753707959305577037389034914598386683745657148122605006033517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19128537929703753707959305577037389034914598386683745657148122605006033517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH3)) = q11EdgeS000G018082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P00AtanDown ^ 2) 2 3 q11EdgeS000G018082P00AtanH3 q11EdgeS000G018082P00AtanH2 q11EdgeS000G018082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4f3fd8d98c2ab05a : q11EdgeS000G018082P00AtanH1 = N3.frac (9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanH1_exact : hsum (-q11EdgeS000G018082P00AtanDown ^ 2) 1 5 = q11EdgeS000G018082P00AtanH1 := by
  have hBridge1 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge8 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (-68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P00AtanH1 = N3.frac (9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f3fd8d98c2ab05a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P00AtanH2 = N3.frac (19128537929703753707959305577037389034914598386683745657148122605006033517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f2974630bee29c64
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68638228199079977881 : Int) * (19128537929703753707959305577037389034914598386683745657148122605006033517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1312948951533763127404049051981574161027891515174421281854341039501636127660765128435904637477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH2) = N3.frac (-1312948951533763127404049051981574161027891515174421281854341039501636127660765128435904637477) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1312948951533763127404049051981574161027891515174421281854341039501636127660765128435904637477 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH2)) = N3.frac (9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH2)) = q11EdgeS000G018082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P00AtanDown ^ 2) 1 4 q11EdgeS000G018082P00AtanH2 q11EdgeS000G018082P00AtanH1 q11EdgeS000G018082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_bb0e0865bfed2d09 : q11EdgeS000G018082P00AtanH0 = N3.frac (8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanH0_exact : hsum (-q11EdgeS000G018082P00AtanDown ^ 2) 0 6 = q11EdgeS000G018082P00AtanH0 := by
  have hBridge1 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge8 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (-68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G018082P00AtanH0 = N3.frac (8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb0e0865bfed2d09
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G018082P00AtanH1 = N3.frac (9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_4f3fd8d98c2ab05a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68638228199079977881 : Int) * (9635659810769759772678260289330177380394142902711130068127649788002153767296713591420475073533403 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-661374616940318568779203021510862328845348283615540855887486068148410037650753882312407974909482729739425717754659043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH1) = N3.frac (-661374616940318568779203021510862328845348283615540855887486068148410037650753882312407974909482729739425717754659043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-661374616940318568779203021510862328845348283615540855887486068148410037650753882312407974909482729739425717754659043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH1)) = N3.frac (8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G018082P00AtanDown ^ 2)) * q11EdgeS000G018082P00AtanH1)) = q11EdgeS000G018082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G018082P00AtanDown ^ 2) 0 5 q11EdgeS000G018082P00AtanH1 q11EdgeS000G018082P00AtanH0 q11EdgeS000G018082P00AtanH1_exact hBridge33
theorem q11EdgeS000G018082P00AtanP0_exact : (q11EdgeS000G018082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G018082P00AtanP0 := by
  have hBridge1 : q11EdgeS000G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G018082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be6aa6b5a18ad81f : q11EdgeS000G018082P00AtanP1 = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanP1_exact : (q11EdgeS000G018082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G018082P00AtanP1 := by
  have hBridge1 : q11EdgeS000G018082P00AtanP1 = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be6aa6b5a18ad81f
  have hBridge2 : q11EdgeS000G018082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge10 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (68638228199079977881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P00AtanP0 * (q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68638228199079977881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (68638228199079977881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P00AtanP0 * (q11EdgeS000G018082P00AtanDown ^ 2)) = q11EdgeS000G018082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00AtanDown ^ 2) 0 q11EdgeS000G018082P00AtanP0 q11EdgeS000G018082P00AtanP1 q11EdgeS000G018082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4da48905ccd53c56 : q11EdgeS000G018082P00AtanP2 = N3.frac (4711206370308977863694907329099449250161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanP2_exact : (q11EdgeS000G018082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G018082P00AtanP2 := by
  have hBridge1 : q11EdgeS000G018082P00AtanP2 = N3.frac (4711206370308977863694907329099449250161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4da48905ccd53c56
  have hBridge2 : q11EdgeS000G018082P00AtanP1 = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_be6aa6b5a18ad81f
  have hBridge3 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge10 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68638228199079977881 : Int) * (68638228199079977881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (4711206370308977863694907329099449250161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P00AtanP1 * (q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (4711206370308977863694907329099449250161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4711206370308977863694907329099449250161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (4711206370308977863694907329099449250161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P00AtanP1 * (q11EdgeS000G018082P00AtanDown ^ 2)) = q11EdgeS000G018082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00AtanDown ^ 2) 1 q11EdgeS000G018082P00AtanP1 q11EdgeS000G018082P00AtanP2 q11EdgeS000G018082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3e4bd05c50d24ad4 : q11EdgeS000G018082P00AtanP3 = N3.frac (323368857938226913049181579933699816316442899079333915688841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanP3_exact : (q11EdgeS000G018082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G018082P00AtanP3 := by
  have hBridge1 : q11EdgeS000G018082P00AtanP3 = N3.frac (323368857938226913049181579933699816316442899079333915688841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3e4bd05c50d24ad4
  have hBridge2 : q11EdgeS000G018082P00AtanP2 = N3.frac (4711206370308977863694907329099449250161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_4da48905ccd53c56
  have hBridge3 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge10 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4711206370308977863694907329099449250161 : Int) * (68638228199079977881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (323368857938226913049181579933699816316442899079333915688841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P00AtanP2 * (q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (323368857938226913049181579933699816316442899079333915688841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323368857938226913049181579933699816316442899079333915688841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (323368857938226913049181579933699816316442899079333915688841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P00AtanP2 * (q11EdgeS000G018082P00AtanDown ^ 2)) = q11EdgeS000G018082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00AtanDown ^ 2) 2 q11EdgeS000G018082P00AtanP2 q11EdgeS000G018082P00AtanP3 q11EdgeS000G018082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_348e1f3dc6ae180c : q11EdgeS000G018082P00AtanP4 = N3.frac (22195465463639893859352345611079492074239720734759526638496756813295585158525921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanP4_exact : (q11EdgeS000G018082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G018082P00AtanP4 := by
  have hBridge1 : q11EdgeS000G018082P00AtanP4 = N3.frac (22195465463639893859352345611079492074239720734759526638496756813295585158525921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_348e1f3dc6ae180c
  have hBridge2 : q11EdgeS000G018082P00AtanP3 = N3.frac (323368857938226913049181579933699816316442899079333915688841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_3e4bd05c50d24ad4
  have hBridge3 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge10 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323368857938226913049181579933699816316442899079333915688841 : Int) * (68638228199079977881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (22195465463639893859352345611079492074239720734759526638496756813295585158525921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P00AtanP3 * (q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (22195465463639893859352345611079492074239720734759526638496756813295585158525921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22195465463639893859352345611079492074239720734759526638496756813295585158525921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (22195465463639893859352345611079492074239720734759526638496756813295585158525921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P00AtanP3 * (q11EdgeS000G018082P00AtanDown ^ 2)) = q11EdgeS000G018082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00AtanDown ^ 2) 3 q11EdgeS000G018082P00AtanP3 q11EdgeS000G018082P00AtanP4 q11EdgeS000G018082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_17bfd732c0ee1907 : q11EdgeS000G018082P00AtanP5 = N3.frac (1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanP5_exact : (q11EdgeS000G018082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G018082P00AtanP5 := by
  have hBridge1 : q11EdgeS000G018082P00AtanP5 = N3.frac (1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17bfd732c0ee1907
  have hBridge2 : q11EdgeS000G018082P00AtanP4 = N3.frac (22195465463639893859352345611079492074239720734759526638496756813295585158525921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_348e1f3dc6ae180c
  have hBridge3 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge10 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22195465463639893859352345611079492074239720734759526638496756813295585158525921 : Int) * (68638228199079977881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P00AtanP4 * (q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P00AtanP4 * (q11EdgeS000G018082P00AtanDown ^ 2)) = q11EdgeS000G018082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00AtanDown ^ 2) 4 q11EdgeS000G018082P00AtanP4 q11EdgeS000G018082P00AtanP5 q11EdgeS000G018082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_95c4e42d17fb2786 : q11EdgeS000G018082P00AtanP6 = N3.frac (104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanP6_exact : (q11EdgeS000G018082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G018082P00AtanP6 := by
  have hBridge1 : q11EdgeS000G018082P00AtanP6 = N3.frac (104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95c4e42d17fb2786
  have hBridge2 : q11EdgeS000G018082P00AtanP5 = N3.frac (1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_17bfd732c0ee1907
  have hBridge3 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (8284819141 : Int) * (8284819141 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (68638228199079977881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G018082P00AtanDown ^ 2) = (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanDown) := pow_two q11EdgeS000G018082P00AtanDown
  have hBridge10 : (q11EdgeS000G018082P00AtanDown ^ 2) = N3.frac (68638228199079977881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1523457423478113518173955709657126192355031589121110328352757602457500434985439449582280231245153401 : Int) * (68638228199079977881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G018082P00AtanP5 * (q11EdgeS000G018082P00AtanDown ^ 2)) = N3.frac (104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G018082P00AtanP5 * (q11EdgeS000G018082P00AtanDown ^ 2)) = q11EdgeS000G018082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G018082P00AtanDown ^ 2) 5 q11EdgeS000G018082P00AtanP5 q11EdgeS000G018082P00AtanP6 q11EdgeS000G018082P00AtanP5_exact hBridge19
def q11EdgeS000G018082P00AtanSeries : QI := ⟨((284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Rat) / (45045 * 2 ^ 507)), ((284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G018082P00AtanShifted : QI := ⟨((284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Rat) / (45045 * 2 ^ 507)), ((284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS000G018082P00AtanPositive : QI := ⟨((560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471 : Rat) / (859165191650390625 * 2 ^ 507)), ((560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS000G018082P00AtanValue : QI := ⟨((1710540442073 : Rat) / 1099511627776), ((1710540442075 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a6f360f5d8ba1787 : q11EdgeS000G018082P00AtanSeries.lo = N3.frac (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6124b33681174a5e : q11EdgeS000G018082P00AtanSeries.hi = N3.frac (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanSeries_exact : atser q11EdgeS000G018082P00AtanRatio = q11EdgeS000G018082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G018082P00AtanRatio q11EdgeS000G018082P00AtanDown q11EdgeS000G018082P00AtanUp q11EdgeS000G018082P00AtanH0 q11EdgeS000G018082P00AtanP6 q11EdgeS000G018082P00AtanSeries
    q11EdgeS000G018082P00AtanDown_exact q11EdgeS000G018082P00AtanUp_exact q11EdgeS000G018082P00AtanH0_exact q11EdgeS000G018082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P00AtanDown = N3.frac (8284819141) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G018082P00AtanUp = N3.frac (16569638283) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G018082P00AtanH0 = N3.frac (8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_bb0e0865bfed2d09
  have hBridge7 : q11EdgeS000G018082P00AtanP6 = N3.frac (104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_95c4e42d17fb2786
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (8284819141 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8284819141 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G018082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (8284819141 : Int) * (8737127519495499391546220729586336935085637632334801912228326059257382850009570671304915276708369409775538397412684857117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (72385521310874164022435983086687869251872765130557287402872637698124665681324423130819181531856810361007253028465076380443771676497 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanH0) = N3.frac (72385521310874164022435983086687869251872765130557287402872637698124665681324423130819181531856810361007253028465076380443771676497) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (8284819141 : Int) * (104567418284273178838974204947025823604450855629362530391918365144838905829223547460072219452002726158642132159531923281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (866322148526499811318049649950376434419444061511970293419159503261388604375447723165128256958304716463299739084341743598972321621 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanP6) = N3.frac (866322148526499811318049649950376434419444061511970293419159503261388604375447723165128256958304716463299739084341743598972321621) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (866322148526499811318049649950376434419444061511970293419159503261388604375447723165128256958304716463299739084341743598972321621 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (866322148526499811318049649950376434419444061511970293419159503261388604375447723165128256958304716463299739084341743598972321621 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanP6) / (13 : Rat)) = N3.frac (866322148526499811318049649950376434419444061511970293419159503261388604375447723165128256958304716463299739084341743598972321621) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((72385521310874164022435983086687869251872765130557287402872637698124665681324423130819181531856810361007253028465076380443771676497 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (866322148526499811318049649950376434419444061511970293419159503261388604375447723165128256958304716463299739084341743598972321621 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanH0) - ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanP6) / (13 : Rat))) = N3.frac (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((72385521310874164022435983086687869251872765130557287402872637698124665681324423130819181531856810361007253028465076380443771676497 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (866322148526499811318049649950376434419444061511970293419159503261388604375447723165128256958304716463299739084341743598972321621 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (284403358456687455604916639579617768469832353482662519615965890330904028656464231763105950341085326140297359246315217162015283139447239746551493939519239549 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanH0) + ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanP6) / (13 : Rat))) = N3.frac (284403358456687455604916639579617768469832353482662519615965890330904028656464231763105950341085326140297359246315217162015283139447239746551493939519239549) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16569638283 : Int) * 549755813888 - (8284819141 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G018082P00AtanUp - q11EdgeS000G018082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((284403358456687455604916639579617768469832353482662519615965890330904028656464231763105950341085326140297359246315217162015283139447239746551493939519239549 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanH0) + ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P00AtanUp - q11EdgeS000G018082P00AtanDown)) = N3.frac (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G018082P00AtanSeries.lo = N3.frac (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6f360f5d8ba1787
  have hBridge52 : q11EdgeS000G018082P00AtanSeries.hi = N3.frac (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6124b33681174a5e
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanH0) - ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanP6) / (13 : Rat))) = q11EdgeS000G018082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanH0) + ((q11EdgeS000G018082P00AtanDown * q11EdgeS000G018082P00AtanP6) / (13 : Rat))) + (q11EdgeS000G018082P00AtanUp - q11EdgeS000G018082P00AtanDown)) = q11EdgeS000G018082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b03f926981a9def7 : q11EdgeS000G018082P00AtanShifted.lo = N3.frac (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d6cf18ab85e72df9 : q11EdgeS000G018082P00AtanShifted.hi = N3.frac (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanShifted_exact : atanS q11EdgeS000G018082P00AtanReduced = q11EdgeS000G018082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G018082P00AtanReduced q11EdgeS000G018082P00AtanRatio q11EdgeS000G018082P00AtanIndex q11EdgeS000G018082P00AtanSeries q11EdgeS000G018082P00AtanShifted
    q11EdgeS000G018082P00AtanIndex_exact q11EdgeS000G018082P00AtanRatio_exact q11EdgeS000G018082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P00AtanSeries.lo = N3.frac (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a6f360f5d8ba1787
  have hBridge5 : q11EdgeS000G018082P00AtanSeries.hi = N3.frac (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_6124b33681174a5e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G018082P00AtanSeries.lo) = N3.frac (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G018082P00AtanSeries.hi) = N3.frac (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G018082P00AtanShifted.lo = N3.frac (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b03f926981a9def7
  have hBridge17 : q11EdgeS000G018082P00AtanShifted.hi = N3.frac (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6cf18ab85e72df9
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G018082P00AtanSeries.lo) = q11EdgeS000G018082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G018082P00AtanSeries.hi) = q11EdgeS000G018082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G018082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_775e3e7911261bf3 : q11EdgeS000G018082P00AtanPositive.lo = N3.frac (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3b9e973b80858ca : q11EdgeS000G018082P00AtanPositive.hi = N3.frac (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G018082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G018082P00AtanPositive_exact : atanP q11EdgeS000G018082P00AtanMagnitude = q11EdgeS000G018082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G018082P00AtanMagnitude q11EdgeS000G018082P00AtanReduced q11EdgeS000G018082P00AtanShifted q11EdgeS000G018082P00AtanPositive
    q11EdgeS000G018082P00AtanReduced_exact q11EdgeS000G018082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P00AtanMagnitude = N3.frac (17250555313323110679) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (1 : Int) * 259965838000000000 < (17250555313323110679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16990589475323110678 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G018082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G018082P00AtanShifted.lo = N3.frac (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b03f926981a9def7
  have hBridge24 : q11EdgeS000G018082P00AtanShifted.hi = N3.frac (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d6cf18ab85e72df9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (284403358473852880830622678405616797671008278316945430179484399301906314453134748117492710882872336444557002293299397351512812598471343025906174214375421309 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P00AtanShifted.hi) = N3.frac (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (284403358456687455604910635967128479826139919398588363507275363583557750702330836987748348918057004287575824907494496110330192472255385258268353061330406019 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P00AtanShifted.lo) = N3.frac (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G018082P00AtanPositive.lo = N3.frac (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_775e3e7911261bf3
  have hBridge46 : q11EdgeS000G018082P00AtanPositive.hi = N3.frac (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3b9e973b80858ca
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G018082P00AtanShifted.hi) = q11EdgeS000G018082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G018082P00AtanShifted.lo) = q11EdgeS000G018082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G018082P00AtanValue_exact : atanI q11EdgeS000G018082P00AtanArgument = q11EdgeS000G018082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G018082P00AtanArgument q11EdgeS000G018082P00AtanMagnitude q11EdgeS000G018082P00AtanPositive q11EdgeS000G018082P00AtanValue
    q11EdgeS000G018082P00AtanMagnitude_exact q11EdgeS000G018082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P00AtanArgument = N3.frac (17250555313323110679) (259965838000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (259965838000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259965837999999999 rfl
  have hInt7 : (0 : Int) * 259965838000000000 ≤ (17250555313323110679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17250555313323110679 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G018082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G018082P00AtanPositive.lo = N3.frac (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_775e3e7911261bf3
  have hBridge10 : q11EdgeS000G018082P00AtanPositive.hi = N3.frac (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f3b9e973b80858ca
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1710540442073 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112192023475169884662204144702070398561260558683958291910247979058518446671707387528477061087526528291640147457352307787105358706017245247832456474881105742201263275114496 rfl
  have hInt13 : (560038643912421859541602652840844978851292910070722972181642093254834053857865969986372430842837972134750162791899729986068355239677157194045765951504739898579801507132471 : Int) * 1099511627776 < ((1710540442073 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 247793034954228822698011016170974532619400185857081389345305877572073220464641648908820061248460661061049527070298921213407803699035019229919456428594094257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS000G018082P00AtanPositive.lo) = N3.frac (1710540442073) 1099511627776 := root129_rdn_cert (1710540442073 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1710540442075 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 112192025454334577385328724791741371369680092820654811210468623962697099592696706178887441342621713795915086152482019434359912545942723514049454437386047210190240871350271 rfl
  have hInt17 : (560038643912749264046761648766660649104800611983607885761804755111205263383047927637936345789481923817123209556720781145104116160499158871420574140869269243315057653681097 : Int) * 1099511627776 ≤ (1710540442075 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 247793032975064129974886436081303559810980651720384870045085232667894567543652330258409680993365475556774588375169209566153249859109540963702458466089152789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS000G018082P00AtanPositive.hi) = N3.frac (1710540442075) 1099511627776 := root129_rup_cert (1710540442075 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G018082P00AtanValue.lo = N3.frac (1710540442073) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G018082P00AtanValue.hi = N3.frac (1710540442075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1710540442073 : Int) * 1099511627776 = (1710540442073 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G018082P00AtanPositive.lo) = q11EdgeS000G018082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1710540442075 : Int) * 1099511627776 = (1710540442075 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G018082P00AtanPositive.hi) = q11EdgeS000G018082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G018082P00 : EV := ⟨⟨((-246808467193 : Rat) / 549755813888), ((-493616934383 : Rat) / 1099511627776)⟩, ⟨((422385632239 : Rat) / 549755813888), ((844771264479 : Rat) / 1099511627776)⟩, ⟨((1710540442073 : Rat) / 1099511627776), ((1710540442075 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G018082P00AtU_exact : edge q11EdgeS000G018082P00U q11EdgeS000G018082Y = q11EdgeS000G018082P00 := by
  refine q11Edge082_exact q11EdgeS000G018082P00U q11EdgeS000G018082Y q11EdgeS000G018082P00LogArgument q11EdgeS000G018082P00AtanArgument q11EdgeS000G018082P00LogValue q11EdgeS000G018082P00AtanValue q11EdgeS000G018082P00
    q11EdgeS000G018082P00LogArgument_exact q11EdgeS000G018082P00AtanArgument_exact q11EdgeS000G018082P00LogValue_exact q11EdgeS000G018082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G018082P00U = N3.frac (17250555313323110679) (8001610911236605000) := rfl
  have hBridge5 : q11EdgeS000G018082Y = N3.frac (51993167600000) (1600322182247321) := rfl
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
  have hInt17 : 0 < (8001610911236605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8001610911236604999 rfl
  have hInt18 : (0 : Int) * 8001610911236605000 ≤ (17250555313323110679 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17250555313323110679 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G018082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1600322182247321 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1600322182247320 rfl
  have hInt22 : (0 : Int) * 1600322182247321 ≤ (51993167600000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51993167600000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G018082P00LogValue.lo = N3.frac (422385632239) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G018082P00LogValue.hi = N3.frac (844771264479) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (422385632239 : Int) * (549755813888 : Int) = (422385632239 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.lo) = N3.frac (422385632239) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (844771264479 : Int) * (1099511627776 : Int) = (844771264479 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.hi) = N3.frac (844771264479) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G018082P00AtanValue.lo = N3.frac (1710540442073) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G018082P00AtanValue.hi = N3.frac (1710540442075) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((422385632239 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-127370181649 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.lo) - (1 : Rat)) = N3.frac (-127370181649) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4398932118921981106312970240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (17250555313323110679 : Int) * (-127370181649 : Int) * (4398932118921981106312970240000 : Int) = (-2197206363804086717013961729671 : Int) * 8001610911236605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.lo) - (1 : Rat))) = N3.frac (-2197206363804086717013961729671) (4398932118921981106312970240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (51993167600000 : Int) * (1710540442073 : Int) * (13746662871631190957228032 : Int) = (694815749150621722146875 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G018082Y * q11EdgeS000G018082P00AtanValue.lo) = N3.frac (694815749150621722146875) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (4398932118921981106312970240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (4398932118921981106312970240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2197206363804086717013961729671 : Int) * 13746662871631190957228032 + (694815749150621722146875 : Int) * 4398932118921981106312970240000) * (4398932118921981106312970240000 : Int) = (-1974865324075887765926961729671 : Int) * 4398932118921981106312970240000 * 13746662871631190957228032 := rfl
  have hBridge57 : ((q11EdgeS000G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P00AtanValue.lo)) = N3.frac (-1974865324075887765926961729671) (4398932118921981106312970240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((844771264479 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-254740363297 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.hi) - (1 : Rat)) = N3.frac (-254740363297) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (8001610911236605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (17250555313323110679 : Int) * (-254740363297 : Int) * (8797864237843962212625940480000 : Int) = (-4394412727590922878714600348663 : Int) * 8001610911236605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.hi) - (1 : Rat))) = N3.frac (-4394412727590922878714600348663) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1600322182247321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (51993167600000 : Int) * (1710540442075 : Int) * (13746662871631190957228032 : Int) = (694815749151434115390625 : Int) * 1600322182247321 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G018082Y * q11EdgeS000G018082P00AtanValue.hi) = N3.frac (694815749151434115390625) (13746662871631190957228032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (13746662871631190957228032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (8797864237843962212625940480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4394412727590922878714600348663 : Int) * 13746662871631190957228032 + (694815749151434115390625 : Int) * 8797864237843962212625940480000) * (8797864237843962212625940480000 : Int) = (-3949730648134005044864600348663 : Int) * 8797864237843962212625940480000 * 13746662871631190957228032 := rfl
  have hBridge77 : ((q11EdgeS000G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P00AtanValue.hi)) = N3.frac (-3949730648134005044864600348663) (8797864237843962212625940480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (4398932118921981106312970240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-493616934386 : Int) * 4398932118921981106312970240000 ≤ (-1974865324075887765926961729671 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1322376341383360422232985698304 rfl
  have hInt80 : (-1974865324075887765926961729671 : Int) * 1099511627776 < ((-493616934386 : Int)+1) * 4398932118921981106312970240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3076555777538620684079984541695 rfl
  have hBridge81 : (rdn ((q11EdgeS000G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P00AtanValue.lo))) = N3.frac (-493616934386) 1099511627776 := root129_rdn_cert (-493616934386 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (8797864237843962212625940480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-493616934383 : Int)-1) * 8797864237843962212625940480000 < (-3949730648134005044864600348663 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4587881283081679374297189056511 rfl
  have hInt84 : (-3949730648134005044864600348663 : Int) * 1099511627776 ≤ (-493616934383 : Int) * 8797864237843962212625940480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4209982954762282838328751423488 rfl
  have hBridge85 : (rup ((q11EdgeS000G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P00AtanValue.hi))) = N3.frac (-493616934383) 1099511627776 := root129_rup_cert (-493616934383 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G018082P00.g.lo = N3.frac (-246808467193) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-493616934386 : Int) * 549755813888 = (-246808467193 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P00AtanValue.lo))) = q11EdgeS000G018082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G018082P00.g.hi = N3.frac (-493616934383) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-493616934383 : Int) * 1099511627776 = (-493616934383 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G018082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G018082Y * q11EdgeS000G018082P00AtanValue.hi))) = q11EdgeS000G018082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G018082P00.l.lo = N3.frac (422385632239) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (422385632239 : Int) * 549755813888 = (422385632239 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.lo) = q11EdgeS000G018082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G018082P00.l.hi = N3.frac (844771264479) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (844771264479 : Int) * 1099511627776 = (844771264479 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G018082P00LogValue.hi) = q11EdgeS000G018082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G018082P00.a.lo = N3.frac (1710540442073) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1710540442073 : Int) * 1099511627776 = (1710540442073 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G018082P00AtanValue.lo = q11EdgeS000G018082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G018082P00.a.hi = N3.frac (1710540442075) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1710540442075 : Int) * 1099511627776 = (1710540442075 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G018082P00AtanValue.hi = q11EdgeS000G018082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G018082P00_exact : edge (q11EdgeS000G018082X - pinnedEdge 0) q11EdgeS000G018082Y = q11EdgeS000G018082P00 := by
  rw [q11EdgeS000G018082P00U_exact]
  exact q11EdgeS000G018082P00AtU_exact

end Li2Lean.P0.Q11Data
end
