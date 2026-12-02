/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G036.Coordinates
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
def q11EdgeS000G036082P07U : Rat := ((32010001679091089947 : Rat) / 25019603451151905625)
def q11EdgeS000G036082P07LogArgument : Rat := ((1027210268950057104955390839404444462809 : Rat) / 625980556852892346399975699068906640625)
def q11EdgeS000G036082P07AtanArgument : Rat := ((32010001679091089947 : Rat) / 1603141121250000000)
theorem q11EdgeS000G036082P07U_exact : q11EdgeS000G036082X - pinnedEdge 7 = q11EdgeS000G036082P07U := by
  have hBridge1 : q11EdgeS000G036082X = N3.frac (481256444493095870201) (200156827609215245000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200156827609215245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (25019603451151905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481256444493095870201 : Int) * 32 - (36 : Int) * 200156827609215245000) * (25019603451151905625 : Int) = (32010001679091089947 : Int) * 200156827609215245000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G036082X - pinnedEdge 7) = N3.frac (32010001679091089947) (25019603451151905625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G036082P07U = N3.frac (32010001679091089947) (25019603451151905625) := rfl
  have hInt9 : (25019603451151905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (25019603451151905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (32010001679091089947 : Int) * 25019603451151905625 = (32010001679091089947 : Int) * 25019603451151905625 := rfl
  have hBridge12 : (q11EdgeS000G036082X - pinnedEdge 7) = q11EdgeS000G036082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G036082P07LogArgument_exact : q11EdgeS000G036082P07U ^ 2 + q11EdgeS000G036082Y ^ 2 = q11EdgeS000G036082P07LogArgument := by
  have hBridge1 : q11EdgeS000G036082P07U = N3.frac (32010001679091089947) (25019603451151905625) := rfl
  have hInt2 : (25019603451151905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (25019603451151905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (625980556852892346399975699068906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32010001679091089947 : Int) * (32010001679091089947 : Int) * (625980556852892346399975699068906640625 : Int) = (1024640207495414397753828339404444462809 : Int) * 25019603451151905625 * 25019603451151905625 := rfl
  have hBridge6 : (q11EdgeS000G036082P07U * q11EdgeS000G036082P07U) = N3.frac (1024640207495414397753828339404444462809) (625980556852892346399975699068906640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07U ^ 2) = (q11EdgeS000G036082P07U * q11EdgeS000G036082P07U) := pow_two q11EdgeS000G036082P07U
  have hBridge8 : (q11EdgeS000G036082P07U ^ 2) = N3.frac (1024640207495414397753828339404444462809) (625980556852892346399975699068906640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt10 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2565025794000000 : Int) * (2565025794000000 : Int) * (1602510225543404406783937789616401 : Int) = (6579357323885330436000000000000 : Int) * 40031365521843049 * 40031365521843049 := rfl
  have hBridge14 : (q11EdgeS000G036082Y * q11EdgeS000G036082Y) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G036082Y ^ 2) = (q11EdgeS000G036082Y * q11EdgeS000G036082Y) := pow_two q11EdgeS000G036082Y
  have hBridge16 : (q11EdgeS000G036082Y ^ 2) = N3.frac (6579357323885330436000000000000) (1602510225543404406783937789616401) := hBridge15.trans hBridge14
  have hInt17 : (625980556852892346399975699068906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1602510225543404406783937789616401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (625980556852892346399975699068906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1024640207495414397753828339404444462809 : Int) * 1602510225543404406783937789616401 + (6579357323885330436000000000000 : Int) * 625980556852892346399975699068906640625) * (625980556852892346399975699068906640625 : Int) = (1027210268950057104955390839404444462809 : Int) * 625980556852892346399975699068906640625 * 1602510225543404406783937789616401 := rfl
  have hBridge21 : ((q11EdgeS000G036082P07U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = N3.frac (1027210268950057104955390839404444462809) (625980556852892346399975699068906640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G036082P07LogArgument = N3.frac (1027210268950057104955390839404444462809) (625980556852892346399975699068906640625) := rfl
  have hInt23 : (625980556852892346399975699068906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (625980556852892346399975699068906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1027210268950057104955390839404444462809 : Int) * 625980556852892346399975699068906640625 = (1027210268950057104955390839404444462809 : Int) * 625980556852892346399975699068906640625 := rfl
  have hBridge26 : ((q11EdgeS000G036082P07U ^ 2) + (q11EdgeS000G036082Y ^ 2)) = q11EdgeS000G036082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G036082P07AtanArgument_exact : q11EdgeS000G036082P07U / q11EdgeS000G036082Y = q11EdgeS000G036082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G036082P07U = N3.frac (32010001679091089947) (25019603451151905625) := rfl
  have hBridge2 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
  have hInt3 : (25019603451151905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1603141121250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2565025794000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32010001679091089947 : Int) * 40031365521843049 * (1603141121250000000 : Int) = (32010001679091089947 : Int) * 25019603451151905625 * (2565025794000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G036082P07U / q11EdgeS000G036082Y) = N3.frac (32010001679091089947) (1603141121250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G036082P07AtanArgument = N3.frac (32010001679091089947) (1603141121250000000) := rfl
  have hInt10 : (1603141121250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1603141121250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (32010001679091089947 : Int) * 1603141121250000000 = (32010001679091089947 : Int) * 1603141121250000000 := rfl
  have hBridge13 : (q11EdgeS000G036082P07U / q11EdgeS000G036082Y) = q11EdgeS000G036082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G036082P07LogK : Int := 1
def q11EdgeS000G036082P07LogDown : Rat := ((902128366861 : Rat) / 1099511627776)
def q11EdgeS000G036082P07LogUp : Rat := ((451064183431 : Rat) / 549755813888)
def q11EdgeS000G036082P07LogY : Rat := ((-197383260915 : Rat) / 2001639994637)
theorem q11EdgeS000G036082P07LogK_exact : logRed q11EdgeS000G036082P07LogArgument = q11EdgeS000G036082P07LogK := by
  have hBridge1 : q11EdgeS000G036082P07LogArgument = N3.frac (1027210268950057104955390839404444462809) (625980556852892346399975699068906640625) := rfl
  have hInt2 : (625980556852892346399975699068906640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-310404807760791413490803816299608269286 : Int) * 1027210268950057104955390839404444462809 + (509362475515808136153452272747160507239 : Int) * 625980556852892346399975699068906640625 = 1 := rfl
  have hBridge4 : q11EdgeS000G036082P07LogArgument.num = (1027210268950057104955390839404444462809 : Int) ∧ q11EdgeS000G036082P07LogArgument.den = (625980556852892346399975699068906640625 : Nat) := N3.canonical hInt2 (-310404807760791413490803816299608269286) (509362475515808136153452272747160507239) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1027210268950057104955390839404444462809 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1027210268950057104955390839404444462809 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1027210268950057104955390839404444462809 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 625980556852892346399975699068906640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (625980556852892346399975699068906640625 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 625980556852892346399975699068906640625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (625980556852892346399975699068906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1251961113705784692799951398137813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1027210268950057104955390839404444462809 : Int) * 1 * (1251961113705784692799951398137813281250 : Int) = (1027210268950057104955390839404444462809 : Int) * 625980556852892346399975699068906640625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G036082P07LogArgument / pow2z (1 : Int)) = N3.frac (1027210268950057104955390839404444462809) (1251961113705784692799951398137813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1251961113705784692799951398137813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251961113705784692799951398137813281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1027210268950057104955390839404444462809 : Int) * 3 ≤ (4 : Int) * 1251961113705784692799951398137813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1926213647972967456333633074337919736573 rfl
  have hBridge42 : (q11EdgeS000G036082P07LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1251961113705784692799951398137813281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251961113705784692799951398137813281249 rfl
  have hInt45 : (2 : Int) * 1251961113705784692799951398137813281250 ≤ (1027210268950057104955390839404444462809 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 577708579438601929266269721937706825927 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G036082P07LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G036082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G036082P07LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1027210268950057104955390839404444462809 : Int) - (Nat.log2 625980556852892346399975699068906640625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G036082P07LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G036082P07LogDown_exact : rdn (q11EdgeS000G036082P07LogArgument / pow2z q11EdgeS000G036082P07LogK) = q11EdgeS000G036082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogArgument = N3.frac (1027210268950057104955390839404444462809) (625980556852892346399975699068906640625) := rfl
  have hInt10 : (625980556852892346399975699068906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251961113705784692799951398137813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1027210268950057104955390839404444462809 : Int) * 1 * (1251961113705784692799951398137813281250 : Int) = (1027210268950057104955390839404444462809 : Int) * 625980556852892346399975699068906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P07LogArgument / pow2z q11EdgeS000G036082P07LogK) = N3.frac (1027210268950057104955390839404444462809) (1251961113705784692799951398137813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1251961113705784692799951398137813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902128366861 : Int) * 1251961113705784692799951398137813281250 ≤ (1027210268950057104955390839404444462809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 621769353543117517620641688295310726534 rfl
  have hInt18 : (1027210268950057104955390839404444462809 : Int) * 1099511627776 < ((902128366861 : Int)+1) * 1251961113705784692799951398137813281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 630191760162667175179309709842502554715 rfl
  have hBridge19 : (rdn (q11EdgeS000G036082P07LogArgument / pow2z q11EdgeS000G036082P07LogK)) = N3.frac (902128366861) 1099511627776 := root129_rdn_cert (902128366861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P07LogDown = N3.frac (902128366861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902128366861 : Int) * 1099511627776 = (902128366861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G036082P07LogArgument / pow2z q11EdgeS000G036082P07LogK)) = q11EdgeS000G036082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P07LogUp_exact : rup (q11EdgeS000G036082P07LogArgument / pow2z q11EdgeS000G036082P07LogK) = q11EdgeS000G036082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogArgument = N3.frac (1027210268950057104955390839404444462809) (625980556852892346399975699068906640625) := rfl
  have hInt10 : (625980556852892346399975699068906640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1251961113705784692799951398137813281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1027210268950057104955390839404444462809 : Int) * 1 * (1251961113705784692799951398137813281250 : Int) = (1027210268950057104955390839404444462809 : Int) * 625980556852892346399975699068906640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P07LogArgument / pow2z q11EdgeS000G036082P07LogK) = N3.frac (1027210268950057104955390839404444462809) (1251961113705784692799951398137813281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1251961113705784692799951398137813281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902128366862 : Int)-1) * 1251961113705784692799951398137813281250 < (1027210268950057104955390839404444462809 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 621769353543117517620641688295310726533 rfl
  have hInt18 : (1027210268950057104955390839404444462809 : Int) * 1099511627776 ≤ (902128366862 : Int) * 1251961113705784692799951398137813281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 630191760162667175179309709842502554716 rfl
  have hBridge19 : (rup (q11EdgeS000G036082P07LogArgument / pow2z q11EdgeS000G036082P07LogK)) = N3.frac (902128366862) 1099511627776 := root129_rup_cert (902128366862 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G036082P07LogUp = N3.frac (451064183431) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902128366862 : Int) * 549755813888 = (451064183431 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G036082P07LogArgument / pow2z q11EdgeS000G036082P07LogK)) = q11EdgeS000G036082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G036082P07LogY_exact : logCoordinate q11EdgeS000G036082P07LogDown = q11EdgeS000G036082P07LogY := by
  have hBridge1 : q11EdgeS000G036082P07LogDown = N3.frac (902128366861) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((902128366861 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-197383260915 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G036082P07LogDown - (1 : Rat)) = N3.frac (-197383260915) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((902128366861 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2001639994637 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G036082P07LogDown + (1 : Rat)) = N3.frac (2001639994637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-197383260915 : Int) * 1099511627776 * (2001639994637 : Int) = (-197383260915 : Int) * 1099511627776 * (2001639994637 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G036082P07LogDown - (1 : Rat)) / (q11EdgeS000G036082P07LogDown + (1 : Rat))) = N3.frac (-197383260915) (2001639994637) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G036082P07LogDown = ((q11EdgeS000G036082P07LogDown - (1 : Rat)) / (q11EdgeS000G036082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G036082P07LogDown = N3.frac (-197383260915) (2001639994637) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt23 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-197383260915 : Int) * 2001639994637 = (-197383260915 : Int) * 2001639994637 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G036082P07LogDown = q11EdgeS000G036082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G036082P07LogH0 : Rat := ((79756134724350559957906629579404284447168313658124955734082471277911886183888880775893819137323420295609955921837778104321148 : Rat) / 79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373)
def q11EdgeS000G036082P07LogH1 : Rat := ((19958257544115202073977265729736730782838640009703699291610882040511624437603059335403939315919353997 : Rat) / 59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151)
def q11EdgeS000G036082P07LogH2 : Rat := ((4986955189031709127664593200645172466342023328436244307404735465887611324768 : Rat) / 24761477192860309148556353930088527517055331967557145008398334053149924049465)
def q11EdgeS000G036082P07LogH3 : Rat := ((177924104279309620655304840006002755368704470821671 : Rat) / 1236045919851532405089028281708258369612137772720797)
def q11EdgeS000G036082P07LogH4 : Rat := ((44422830714639453976114484 : Rat) / 396649704144910529487415131)
def q11EdgeS000G036082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P07LogP1 : Rat := ((38960151689438966637225 : Rat) / 4006562668130409388761769)
def q11EdgeS000G036082P07LogP2 : Rat := ((1517893419664093966266585159754646624755700625 : Rat) / 16052544413656265001156211450756602202755036009361)
def q11EdgeS000G036082P07LogP3 : Rat := ((59137357878514340922591709853525785998535545552409311965505080765625 : Rat) / 64315525176260543243003516701528642901442420694953623398437231306882919609)
def q11EdgeS000G036082P07LogP4 : Rat := ((2304000433459557283428336023220967880881962298169838230797972602799219977392963434625390625 : Rat) / 257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321)
def q11EdgeS000G036082P07LogP5 : Rat := ((89764206380117482131593421659295727887948772024456433913667250778819385791907460389564883322153409475258291015625 : Rat) / 1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849)
def q11EdgeS000G036082P07LogP6 : Rat := ((3497227096851482189305477828352439224660864278466883807107123816868004617828515153464920448444280272597468078926578452986054336181640625 : Rat) / 4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881)
theorem q11EdgeS000G036082P07LogH6_exact : hsum (q11EdgeS000G036082P07LogY ^ 2) 6 0 = q11EdgeS000G036082P07LogH6 := by
  have hBridge1 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt2 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge6 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge8 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G036082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G036082P07LogH5_exact : hsum (q11EdgeS000G036082P07LogY ^ 2) 5 1 = q11EdgeS000G036082P07LogH5 := by
  have hBridge1 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt2 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge6 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge8 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38960151689438966637225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4006562668130409388761769 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH6)) = q11EdgeS000G036082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 5 0 q11EdgeS000G036082P07LogH6 q11EdgeS000G036082P07LogH5 q11EdgeS000G036082P07LogH6_exact hBridge32
theorem q11EdgeS000G036082P07LogH4_exact : hsum (q11EdgeS000G036082P07LogY ^ 2) 4 2 = q11EdgeS000G036082P07LogH4 := by
  have hBridge1 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt2 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge6 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge8 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogH4 = N3.frac (44422830714639453976114484) (396649704144910529487415131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44072189349434503276379459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38960151689438966637225 : Int) * (1 : Int) * (44072189349434503276379459 : Int) = (38960151689438966637225 : Int) * 4006562668130409388761769 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH5) = N3.frac (38960151689438966637225) (44072189349434503276379459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44072189349434503276379459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (396649704144910529487415131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44072189349434503276379459 + (38960151689438966637225 : Int) * 9) * (396649704144910529487415131 : Int) = (44422830714639453976114484 : Int) * 9 * 44072189349434503276379459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH5)) = N3.frac (44422830714639453976114484) (396649704144910529487415131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (396649704144910529487415131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (396649704144910529487415131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44422830714639453976114484 : Int) * 396649704144910529487415131 = (44422830714639453976114484 : Int) * 396649704144910529487415131 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH5)) = q11EdgeS000G036082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 4 1 q11EdgeS000G036082P07LogH5 q11EdgeS000G036082P07LogH4 q11EdgeS000G036082P07LogH5_exact hBridge32
theorem q11EdgeS000G036082P07LogH3_exact : hsum (q11EdgeS000G036082P07LogY ^ 2) 3 3 = q11EdgeS000G036082P07LogH3 := by
  have hBridge1 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt2 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge6 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge8 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogH3 = N3.frac (177924104279309620655304840006002755368704470821671) (1236045919851532405089028281708258369612137772720797) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P07LogH4 = N3.frac (44422830714639453976114484) (396649704144910529487415131) := rfl
  have hInt19 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (396649704144910529487415131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (176577988550218915012718325958322624230305396102971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38960151689438966637225 : Int) * (44422830714639453976114484 : Int) * (176577988550218915012718325958322624230305396102971 : Int) = (192302247012957948940930578240018734057010674100 : Int) * 4006562668130409388761769 * 396649704144910529487415131 := rfl
  have hBridge23 : ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH4) = N3.frac (192302247012957948940930578240018734057010674100) (176577988550218915012718325958322624230305396102971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (176577988550218915012718325958322624230305396102971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1236045919851532405089028281708258369612137772720797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 176577988550218915012718325958322624230305396102971 + (192302247012957948940930578240018734057010674100 : Int) * 7) * (1236045919851532405089028281708258369612137772720797 : Int) = (177924104279309620655304840006002755368704470821671 : Int) * 7 * 176577988550218915012718325958322624230305396102971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH4)) = N3.frac (177924104279309620655304840006002755368704470821671) (1236045919851532405089028281708258369612137772720797) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1236045919851532405089028281708258369612137772720797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1236045919851532405089028281708258369612137772720797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (177924104279309620655304840006002755368704470821671 : Int) * 1236045919851532405089028281708258369612137772720797 = (177924104279309620655304840006002755368704470821671 : Int) * 1236045919851532405089028281708258369612137772720797 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH4)) = q11EdgeS000G036082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 3 2 q11EdgeS000G036082P07LogH4 q11EdgeS000G036082P07LogH3 q11EdgeS000G036082P07LogH4_exact hBridge32
theorem q11EdgeS000G036082P07LogH2_exact : hsum (q11EdgeS000G036082P07LogY ^ 2) 2 4 = q11EdgeS000G036082P07LogH2 := by
  have hBridge1 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt2 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge6 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge8 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogH2 = N3.frac (4986955189031709127664593200645172466342023328436244307404735465887611324768) (24761477192860309148556353930088527517055331967557145008398334053149924049465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P07LogH3 = N3.frac (177924104279309620655304840006002755368704470821671) (1236045919851532405089028281708258369612137772720797) := rfl
  have hInt19 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1236045919851532405089028281708258369612137772720797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4952295438572061829711270786017705503411066393511429001679666810629984809893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38960151689438966637225 : Int) * (177924104279309620655304840006002755368704470821671 : Int) * (4952295438572061829711270786017705503411066393511429001679666810629984809893 : Int) = (6931950091929459590664482925493392586191386984963061145013731051525302975 : Int) * 4006562668130409388761769 * 1236045919851532405089028281708258369612137772720797 := rfl
  have hBridge23 : ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH3) = N3.frac (6931950091929459590664482925493392586191386984963061145013731051525302975) (4952295438572061829711270786017705503411066393511429001679666810629984809893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4952295438572061829711270786017705503411066393511429001679666810629984809893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24761477192860309148556353930088527517055331967557145008398334053149924049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4952295438572061829711270786017705503411066393511429001679666810629984809893 + (6931950091929459590664482925493392586191386984963061145013731051525302975 : Int) * 5) * (24761477192860309148556353930088527517055331967557145008398334053149924049465 : Int) = (4986955189031709127664593200645172466342023328436244307404735465887611324768 : Int) * 5 * 4952295438572061829711270786017705503411066393511429001679666810629984809893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH3)) = N3.frac (4986955189031709127664593200645172466342023328436244307404735465887611324768) (24761477192860309148556353930088527517055331967557145008398334053149924049465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24761477192860309148556353930088527517055331967557145008398334053149924049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24761477192860309148556353930088527517055331967557145008398334053149924049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4986955189031709127664593200645172466342023328436244307404735465887611324768 : Int) * 24761477192860309148556353930088527517055331967557145008398334053149924049465 = (4986955189031709127664593200645172466342023328436244307404735465887611324768 : Int) * 24761477192860309148556353930088527517055331967557145008398334053149924049465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH3)) = q11EdgeS000G036082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 2 3 q11EdgeS000G036082P07LogH3 q11EdgeS000G036082P07LogH2 q11EdgeS000G036082P07LogH3_exact hBridge32
theorem q11EdgeS000G036082P07LogH1_exact : hsum (q11EdgeS000G036082P07LogY ^ 2) 1 5 = q11EdgeS000G036082P07LogH1 := by
  have hBridge1 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt2 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge6 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge8 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogH1 = N3.frac (19958257544115202073977265729736730782838640009703699291610882040511624437603059335403939315919353997) (59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P07LogH2 = N3.frac (4986955189031709127664593200645172466342023328436244307404735465887611324768) (24761477192860309148556353930088527517055331967557145008398334053149924049465) := rfl
  have hInt19 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24761477192860309148556353930088527517055331967557145008398334053149924049465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19841682025735335975820830071153963264849098237570279453895399600782026780723057194698235374131380717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38960151689438966637225 : Int) * (4986955189031709127664593200645172466342023328436244307404735465887611324768 : Int) * (19841682025735335975820830071153963264849098237570279453895399600782026780723057194698235374131380717 : Int) = (38858506126622032718811886194255839329847257377806612571827479909865885626667380235234647262657760 : Int) * 4006562668130409388761769 * 24761477192860309148556353930088527517055331967557145008398334053149924049465 := rfl
  have hBridge23 : ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH2) = N3.frac (38858506126622032718811886194255839329847257377806612571827479909865885626667380235234647262657760) (19841682025735335975820830071153963264849098237570279453895399600782026780723057194698235374131380717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19841682025735335975820830071153963264849098237570279453895399600782026780723057194698235374131380717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 19841682025735335975820830071153963264849098237570279453895399600782026780723057194698235374131380717 + (38858506126622032718811886194255839329847257377806612571827479909865885626667380235234647262657760 : Int) * 3) * (59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151 : Int) = (19958257544115202073977265729736730782838640009703699291610882040511624437603059335403939315919353997 : Int) * 3 * 19841682025735335975820830071153963264849098237570279453895399600782026780723057194698235374131380717 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH2)) = N3.frac (19958257544115202073977265729736730782838640009703699291610882040511624437603059335403939315919353997) (59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (19958257544115202073977265729736730782838640009703699291610882040511624437603059335403939315919353997 : Int) * 59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151 = (19958257544115202073977265729736730782838640009703699291610882040511624437603059335403939315919353997 : Int) * 59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH2)) = q11EdgeS000G036082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 1 4 q11EdgeS000G036082P07LogH2 q11EdgeS000G036082P07LogH1 q11EdgeS000G036082P07LogH2_exact hBridge32
theorem q11EdgeS000G036082P07LogH0_exact : hsum (q11EdgeS000G036082P07LogY ^ 2) 0 6 = q11EdgeS000G036082P07LogH0 := by
  have hBridge1 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt2 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge6 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge8 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G036082P07LogH0 = N3.frac (79756134724350559957906629579404284447168313658124955734082471277911886183888880775893819137323420295609955921837778104321148) (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G036082P07LogH1 = N3.frac (19958257544115202073977265729736730782838640009703699291610882040511624437603059335403939315919353997) (59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151) := rfl
  have hInt19 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (38960151689438966637225 : Int) * (19958257544115202073977265729736730782838640009703699291610882040511624437603059335403939315919353997 : Int) * (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 : Int) = (259192247125205963764017469903473151784277300394942791963484594569366591599784680425233916877401111614178512222119150912775 : Int) * 4006562668130409388761769 * 59525046077206007927462490213461889794547294712710838361686198802346080342169171584094706122394142151 := rfl
  have hBridge23 : ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH1) = N3.frac (259192247125205963764017469903473151784277300394942791963484594569366591599784680425233916877401111614178512222119150912775) (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 + (259192247125205963764017469903473151784277300394942791963484594569366591599784680425233916877401111614178512222119150912775 : Int) * 1) * (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 : Int) = (79756134724350559957906629579404284447168313658124955734082471277911886183888880775893819137323420295609955921837778104321148 : Int) * 1 * 79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH1)) = N3.frac (79756134724350559957906629579404284447168313658124955734082471277911886183888880775893819137323420295609955921837778104321148) (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79756134724350559957906629579404284447168313658124955734082471277911886183888880775893819137323420295609955921837778104321148 : Int) * 79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 = (79756134724350559957906629579404284447168313658124955734082471277911886183888880775893819137323420295609955921837778104321148 : Int) * 79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G036082P07LogY ^ 2) * q11EdgeS000G036082P07LogH1)) = q11EdgeS000G036082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 0 5 q11EdgeS000G036082P07LogH1 q11EdgeS000G036082P07LogH0 q11EdgeS000G036082P07LogH1_exact hBridge32
theorem q11EdgeS000G036082P07LogP0_exact : (q11EdgeS000G036082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P07LogP0 := by
  have hBridge1 : q11EdgeS000G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G036082P07LogP1_exact : (q11EdgeS000G036082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P07LogP1 := by
  have hBridge1 : q11EdgeS000G036082P07LogP1 = N3.frac (38960151689438966637225) (4006562668130409388761769) := rfl
  have hBridge2 : q11EdgeS000G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt4 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge8 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge10 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (38960151689438966637225 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 1 * 4006562668130409388761769 := rfl
  have hBridge15 : (q11EdgeS000G036082P07LogP0 * (q11EdgeS000G036082P07LogY ^ 2)) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38960151689438966637225 : Int) * 4006562668130409388761769 = (38960151689438966637225 : Int) * 4006562668130409388761769 := rfl
  have hBridge19 : (q11EdgeS000G036082P07LogP0 * (q11EdgeS000G036082P07LogY ^ 2)) = q11EdgeS000G036082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 0 q11EdgeS000G036082P07LogP0 q11EdgeS000G036082P07LogP1 q11EdgeS000G036082P07LogP0_exact hBridge19
theorem q11EdgeS000G036082P07LogP2_exact : (q11EdgeS000G036082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P07LogP2 := by
  have hBridge1 : q11EdgeS000G036082P07LogP2 = N3.frac (1517893419664093966266585159754646624755700625) (16052544413656265001156211450756602202755036009361) := rfl
  have hBridge2 : q11EdgeS000G036082P07LogP1 = N3.frac (38960151689438966637225) (4006562668130409388761769) := rfl
  have hBridge3 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt4 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge8 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge10 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge9.trans hBridge8
  have hInt11 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16052544413656265001156211450756602202755036009361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38960151689438966637225 : Int) * (38960151689438966637225 : Int) * (16052544413656265001156211450756602202755036009361 : Int) = (1517893419664093966266585159754646624755700625 : Int) * 4006562668130409388761769 * 4006562668130409388761769 := rfl
  have hBridge15 : (q11EdgeS000G036082P07LogP1 * (q11EdgeS000G036082P07LogY ^ 2)) = N3.frac (1517893419664093966266585159754646624755700625) (16052544413656265001156211450756602202755036009361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16052544413656265001156211450756602202755036009361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16052544413656265001156211450756602202755036009361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1517893419664093966266585159754646624755700625 : Int) * 16052544413656265001156211450756602202755036009361 = (1517893419664093966266585159754646624755700625 : Int) * 16052544413656265001156211450756602202755036009361 := rfl
  have hBridge19 : (q11EdgeS000G036082P07LogP1 * (q11EdgeS000G036082P07LogY ^ 2)) = q11EdgeS000G036082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 1 q11EdgeS000G036082P07LogP1 q11EdgeS000G036082P07LogP2 q11EdgeS000G036082P07LogP1_exact hBridge19
theorem q11EdgeS000G036082P07LogP3_exact : (q11EdgeS000G036082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P07LogP3 := by
  have hBridge1 : q11EdgeS000G036082P07LogP3 = N3.frac (59137357878514340922591709853525785998535545552409311965505080765625) (64315525176260543243003516701528642901442420694953623398437231306882919609) := rfl
  have hBridge2 : q11EdgeS000G036082P07LogP2 = N3.frac (1517893419664093966266585159754646624755700625) (16052544413656265001156211450756602202755036009361) := rfl
  have hBridge3 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt4 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge8 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge10 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge9.trans hBridge8
  have hInt11 : (16052544413656265001156211450756602202755036009361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64315525176260543243003516701528642901442420694953623398437231306882919609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1517893419664093966266585159754646624755700625 : Int) * (38960151689438966637225 : Int) * (64315525176260543243003516701528642901442420694953623398437231306882919609 : Int) = (59137357878514340922591709853525785998535545552409311965505080765625 : Int) * 16052544413656265001156211450756602202755036009361 * 4006562668130409388761769 := rfl
  have hBridge15 : (q11EdgeS000G036082P07LogP2 * (q11EdgeS000G036082P07LogY ^ 2)) = N3.frac (59137357878514340922591709853525785998535545552409311965505080765625) (64315525176260543243003516701528642901442420694953623398437231306882919609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (64315525176260543243003516701528642901442420694953623398437231306882919609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (64315525176260543243003516701528642901442420694953623398437231306882919609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59137357878514340922591709853525785998535545552409311965505080765625 : Int) * 64315525176260543243003516701528642901442420694953623398437231306882919609 = (59137357878514340922591709853525785998535545552409311965505080765625 : Int) * 64315525176260543243003516701528642901442420694953623398437231306882919609 := rfl
  have hBridge19 : (q11EdgeS000G036082P07LogP2 * (q11EdgeS000G036082P07LogY ^ 2)) = q11EdgeS000G036082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 2 q11EdgeS000G036082P07LogP2 q11EdgeS000G036082P07LogP3 q11EdgeS000G036082P07LogP2_exact hBridge19
theorem q11EdgeS000G036082P07LogP4_exact : (q11EdgeS000G036082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P07LogP4 := by
  have hBridge1 : q11EdgeS000G036082P07LogP4 = N3.frac (2304000433459557283428336023220967880881962298169838230797972602799219977392963434625390625) (257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321) := rfl
  have hBridge2 : q11EdgeS000G036082P07LogP3 = N3.frac (59137357878514340922591709853525785998535545552409311965505080765625) (64315525176260543243003516701528642901442420694953623398437231306882919609) := rfl
  have hBridge3 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt4 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge8 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge10 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge9.trans hBridge8
  have hInt11 : (64315525176260543243003516701528642901442420694953623398437231306882919609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59137357878514340922591709853525785998535545552409311965505080765625 : Int) * (38960151689438966637225 : Int) * (257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321 : Int) = (2304000433459557283428336023220967880881962298169838230797972602799219977392963434625390625 : Int) * 64315525176260543243003516701528642901442420694953623398437231306882919609 * 4006562668130409388761769 := rfl
  have hBridge15 : (q11EdgeS000G036082P07LogP3 * (q11EdgeS000G036082P07LogY ^ 2)) = N3.frac (2304000433459557283428336023220967880881962298169838230797972602799219977392963434625390625) (257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2304000433459557283428336023220967880881962298169838230797972602799219977392963434625390625 : Int) * 257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321 = (2304000433459557283428336023220967880881962298169838230797972602799219977392963434625390625 : Int) * 257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321 := rfl
  have hBridge19 : (q11EdgeS000G036082P07LogP3 * (q11EdgeS000G036082P07LogY ^ 2)) = q11EdgeS000G036082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 3 q11EdgeS000G036082P07LogP3 q11EdgeS000G036082P07LogP4 q11EdgeS000G036082P07LogP3_exact hBridge19
theorem q11EdgeS000G036082P07LogP5_exact : (q11EdgeS000G036082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P07LogP5 := by
  have hBridge1 : q11EdgeS000G036082P07LogP5 = N3.frac (89764206380117482131593421659295727887948772024456433913667250778819385791907460389564883322153409475258291015625) (1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849) := rfl
  have hBridge2 : q11EdgeS000G036082P07LogP4 = N3.frac (2304000433459557283428336023220967880881962298169838230797972602799219977392963434625390625) (257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321) := rfl
  have hBridge3 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt4 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge8 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge10 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge9.trans hBridge8
  have hInt11 : (257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2304000433459557283428336023220967880881962298169838230797972602799219977392963434625390625 : Int) * (38960151689438966637225 : Int) * (1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849 : Int) = (89764206380117482131593421659295727887948772024456433913667250778819385791907460389564883322153409475258291015625 : Int) * 257684182152406960724945845079921600842196081007406226673966228581584763386013729801275784079628321 * 4006562668130409388761769 := rfl
  have hBridge15 : (q11EdgeS000G036082P07LogP4 * (q11EdgeS000G036082P07LogY ^ 2)) = N3.frac (89764206380117482131593421659295727887948772024456433913667250778819385791907460389564883322153409475258291015625) (1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89764206380117482131593421659295727887948772024456433913667250778819385791907460389564883322153409475258291015625 : Int) * 1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849 = (89764206380117482131593421659295727887948772024456433913667250778819385791907460389564883322153409475258291015625 : Int) * 1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849 := rfl
  have hBridge19 : (q11EdgeS000G036082P07LogP4 * (q11EdgeS000G036082P07LogY ^ 2)) = q11EdgeS000G036082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 4 q11EdgeS000G036082P07LogP4 q11EdgeS000G036082P07LogP5 q11EdgeS000G036082P07LogP4_exact hBridge19
theorem q11EdgeS000G036082P07LogP6_exact : (q11EdgeS000G036082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P07LogP6 := by
  have hBridge1 : q11EdgeS000G036082P07LogP6 = N3.frac (3497227096851482189305477828352439224660864278466883807107123816868004617828515153464920448444280272597468078926578452986054336181640625) (4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881) := rfl
  have hBridge2 : q11EdgeS000G036082P07LogP5 = N3.frac (89764206380117482131593421659295727887948772024456433913667250778819385791907460389564883322153409475258291015625) (1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849) := rfl
  have hBridge3 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hInt4 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge8 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge10 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge9.trans hBridge8
  have hInt11 : (1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89764206380117482131593421659295727887948772024456433913667250778819385791907460389564883322153409475258291015625 : Int) * (38960151689438966637225 : Int) * (4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881 : Int) = (3497227096851482189305477828352439224660864278466883807107123816868004617828515153464920448444280272597468078926578452986054336181640625 : Int) * 1032427824379550051871981975448062484355636835814675492754792034848604150549209040200890717148649599792152953371631934459849 * 4006562668130409388761769 := rfl
  have hBridge15 : (q11EdgeS000G036082P07LogP5 * (q11EdgeS000G036082P07LogY ^ 2)) = N3.frac (3497227096851482189305477828352439224660864278466883807107123816868004617828515153464920448444280272597468078926578452986054336181640625) (4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3497227096851482189305477828352439224660864278466883807107123816868004617828515153464920448444280272597468078926578452986054336181640625 : Int) * 4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881 = (3497227096851482189305477828352439224660864278466883807107123816868004617828515153464920448444280272597468078926578452986054336181640625 : Int) * 4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881 := rfl
  have hBridge19 : (q11EdgeS000G036082P07LogP5 * (q11EdgeS000G036082P07LogY ^ 2)) = q11EdgeS000G036082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07LogY ^ 2) 5 q11EdgeS000G036082P07LogP5 q11EdgeS000G036082P07LogP6 q11EdgeS000G036082P07LogP5_exact hBridge19
def q11EdgeS000G036082P07LogPositive : QI := ⟨((136142249557 : Rat) / 274877906944), ((272284499115 : Rat) / 549755813888)⟩
theorem q11EdgeS000G036082P07LogPositive_exact : logPos q11EdgeS000G036082P07LogArgument q11EdgeS000G036082P07LogK = q11EdgeS000G036082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G036082P07LogArgument q11EdgeS000G036082P07LogK q11EdgeS000G036082P07LogDown q11EdgeS000G036082P07LogUp q11EdgeS000G036082P07LogY q11EdgeS000G036082P07LogH0 q11EdgeS000G036082P07LogP6 q11EdgeS000G036082P07LogPositive
    q11EdgeS000G036082P07LogDown_exact q11EdgeS000G036082P07LogUp_exact q11EdgeS000G036082P07LogY_exact q11EdgeS000G036082P07LogH0_exact q11EdgeS000G036082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P07LogDown = N3.frac (902128366861) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082P07LogUp = N3.frac (451064183431) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G036082P07LogY = N3.frac (-197383260915) (2001639994637) := rfl
  have hBridge7 : q11EdgeS000G036082P07LogH0 = N3.frac (79756134724350559957906629579404284447168313658124955734082471277911886183888880775893819137323420295609955921837778104321148) (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373) := rfl
  have hBridge8 : q11EdgeS000G036082P07LogP6 = N3.frac (3497227096851482189305477828352439224660864278466883807107123816868004617828515153464920448444280272597468078926578452986054336181640625) (4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (902128366861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 902128366860 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G036082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2001639994637 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2001639994636 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-197383260915 : Int) * 1 < (0 : Int) * 2001639994637 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 197383260914 rfl
  have hBridge16 : q11EdgeS000G036082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G036082P07LogY) = N3.frac (197383260915) (2001639994637) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-197383260915) (2001639994637))
  have hInt18 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-197383260915 : Int) * (79756134724350559957906629579404284447168313658124955734082471277911886183888880775893819137323420295609955921837778104321148 : Int) * (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 : Int) = (-15742525949868378180097835683479812587304299787702236247333225786376075307014322623555577345118128882948586358791755501869095244636330420 : Int) * 2001639994637 * 79496942477225353994142612109500811295384036357730012942118986683342519592289096095468585220446019183995777409615658953408373 := rfl
  have hBridge22 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0) = N3.frac (-15742525949868378180097835683479812587304299787702236247333225786376075307014322623555577345118128882948586358791755501869095244636330420) (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15742525949868378180097835683479812587304299787702236247333225786376075307014322623555577345118128882948586358791755501869095244636330420 : Int) * (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 : Int) = (-31485051899736756360195671366959625174608599575404472494666451572752150614028645247111154690236257765897172717583511003738190489272660840 : Int) * 1 * 159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) = N3.frac (-31485051899736756360195671366959625174608599575404472494666451572752150614028645247111154690236257765897172717583511003738190489272660840) (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8279757373529494024015442931510884764324210269017045218851151751180582989964797017795925009894346716866350074549473900602002188391924600546539616866284988819197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (197383260915 : Int) * (3497227096851482189305477828352439224660864278466883807107123816868004617828515153464920448444280272597468078926578452986054336181640625 : Int) * (8279757373529494024015442931510884764324210269017045218851151751180582989964797017795925009894346716866350074549473900602002188391924600546539616866284988819197 : Int) = (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875 : Int) * 2001639994637 * 4136486778698203781985726611328878609980309273566397480559811674138632820272518950918968517651912869963409402371674489679109368588251705743956712881 := rfl
  have hBridge32 : ((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) = N3.frac (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875) (8279757373529494024015442931510884764324210269017045218851151751180582989964797017795925009894346716866350074549473900602002188391924600546539616866284988819197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2001639994637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-197383260915 : Int) * (-197383260915 : Int) * (4006562668130409388761769 : Int) = (38960151689438966637225 : Int) * 2001639994637 * 2001639994637 := rfl
  have hBridge37 : (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) = N3.frac (38960151689438966637225) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G036082P07LogY ^ 2) = (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogY) := pow_two q11EdgeS000G036082P07LogY
  have hBridge39 : (q11EdgeS000G036082P07LogY ^ 2) = N3.frac (38960151689438966637225) (4006562668130409388761769) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4006562668130409388761769 - (38960151689438966637225 : Int) * 1) * (4006562668130409388761769 : Int) = (3967602516440970422124544 : Int) * 1 * 4006562668130409388761769 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2)) = N3.frac (3967602516440970422124544) (4006562668130409388761769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8279757373529494024015442931510884764324210269017045218851151751180582989964797017795925009894346716866350074549473900602002188391924600546539616866284988819197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4006562668130409388761769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8199244317839543638004785601590050664126344104075102724134420363562258187437347995120412273610162853314201273730245752781961939604019727993286506652209378230272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3967602516440970422124544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875 : Int) * 4006562668130409388761769 * (8199244317839543638004785601590050664126344104075102724134420363562258187437347995120412273610162853314201273730245752781961939604019727993286506652209378230272 : Int) = (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875 : Int) * 8279757373529494024015442931510884764324210269017045218851151751180582989964797017795925009894346716866350074549473900602002188391924600546539616866284988819197 * (3967602516440970422124544 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))) = N3.frac (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875) (8199244317839543638004785601590050664126344104075102724134420363562258187437347995120412273610162853314201273730245752781961939604019727993286506652209378230272) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8199244317839543638004785601590050664126344104075102724134420363562258187437347995120412273610162853314201273730245752781961939604019727993286506652209378230272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875 : Int) * (4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136 : Int) = (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875 : Int) * 1 * 8199244317839543638004785601590050664126344104075102724134420363562258187437347995120412273610162853314201273730245752781961939604019727993286506652209378230272 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2)))) = N3.frac (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875) (4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G036082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G036082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G036082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G036082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((451064183431 : Int) * 1099511627776 - (902128366861 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G036082P07LogUp - q11EdgeS000G036082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902128366861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (902128366861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (902128366861 : Int) = (1 : Int) * 1099511627776 * (902128366861 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G036082P07LogUp - q11EdgeS000G036082P07LogDown) / q11EdgeS000G036082P07LogDown) = N3.frac (1) (902128366861) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31485051899736756360195671366959625174608599575404472494666451572752150614028645247111154690236257765897172717583511003738190489272660840 : Int) * 4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136 - (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875 : Int) * 159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601) * (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) = (-62460085573888208094433057700828990159857963384169916599488981636498372645423813179018049712092811972114042199794249813037976014401512379049505088003244053562855 : Int) * 159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 * 4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) = N3.frac (-62460085573888208094433057700828990159857963384169916599488981636498372645423813179018049712092811972114042199794249813037976014401512379049505088003244053562855) (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G036082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-62460085573888208094433057700828990159857963384169916599488981636498372645423813179018049712092811972114042199794249813037976014401512379049505088003244053562855 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472) * (150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 : Int) = (74551731619342858663240744915145072837924743207776737896249961437110042459578390551206696138726443936597549210108807512215312825854005051272604386112965410014126399284355782637 : Int) * 315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) + ((q11EdgeS000G036082P07LogK : Rat) * L2.lo)) = N3.frac (74551731619342858663240744915145072837924743207776737896249961437110042459578390551206696138726443936597549210108807512215312825854005051272604386112965410014126399284355782637) (150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31485051899736756360195671366959625174608599575404472494666451572752150614028645247111154690236257765897172717583511003738190489272660840 : Int) * 4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136 + (690294088536844083976158552832437096057915676266032142685213951700068033596270667263397659174996178885493366591148647913963423894907896317138671875 : Int) * 159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601) * (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) = (-62460085573781902804798383711896661742721768071376997585344012686524849696862002701844224029334248732601092788245883834582939122622762011769689271970404698094105 : Int) * 159124259513771255063476044632274375178039651557942116118956989096261595333943613735087316560655547302201307010413733339731556764590895601 * 4099622158919771819002392800795025332063172052037551362067210181781129093718673997560206136805081426657100636865122876390980969802009863996643253326104689115136 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) = N3.frac (-62460085573781902804798383711896661742721768071376997585344012686524849696862002701844224029334248732601092788245883834582939122622762011769689271970404698094105) (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902128366861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-62460085573781902804798383711896661742721768071376997585344012686524849696862002701844224029334248732601092788245883834582939122622762011769689271970404698094105 : Int) * 902128366861 + (1 : Int) * 315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472) * (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) = (-62460085573431984857605109138009939686644940020182878171157723105575368883396877762160346131247717439246896422942108785664829674367575122183469512648474322467353 : Int) * 315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 * 902128366861 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) + ((q11EdgeS000G036082P07LogUp - q11EdgeS000G036082P07LogDown) / q11EdgeS000G036082P07LogDown)) = N3.frac (-62460085573431984857605109138009939686644940020182878171157723105575368883396877762160346131247717439246896422942108785664829674367575122183469512648474322467353) (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G036082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-62460085573431984857605109138009939686644940020182878171157723105575368883396877762160346131247717439246896422942108785664829674367575122183469512648474322467353 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472) * (150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 : Int) = (74551731619560402855146538805647941920984153116857365041492711022705123415515828848886049147502838032342293343765372366468005567759480533425610515391875327189058655270621947923 : Int) * 315670906236822430063184245661216950568864248006891454879175183997146940216337897812135872533991269852596749038614461482105534674754759527741530506110061061865472 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) + ((q11EdgeS000G036082P07LogUp - q11EdgeS000G036082P07LogDown) / q11EdgeS000G036082P07LogDown)) + ((q11EdgeS000G036082P07LogK : Rat) * L2.hi)) = N3.frac (74551731619560402855146538805647941920984153116857365041492711022705123415515828848886049147502838032342293343765372366468005567759480533425610515391875327189058655270621947923) (150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (544568998228 : Int) * 150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 ≤ (74551731619342858663240744915145072837924743207776737896249961437110042459578390551206696138726443936597549210108807512215312825854005051272604386112965410014126399284355782637 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60046155672386481163094563391883944034001417952736102463588125576547032232503075265005340221053741442219866355460855260159147836402820754940819725473130223755748058726307725312 rfl
  have hInt115 : (74551731619342858663240744915145072837924743207776737896249961437110042459578390551206696138726443936597549210108807512215312825854005051272604386112965410014126399284355782637 : Int) * 1099511627776 < ((544568998228 : Int)+1) * 150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90477462184985054168242528846168877396616986438977733671882829317112054098071865326871582640995013179570423064960011459137085662530379856050434368703191312244251941273692274687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) + ((q11EdgeS000G036082P07LogK : Rat) * L2.lo))) = N3.frac (544568998228) 1099511627776 := root129_rdn_cert (544568998228 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((544568998230 : Int)-1) * 150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 < (74551731619560402855146538805647941920984153116857365041492711022705123415515828848886049147502838032342293343765372366468005567759480533425610515391875327189058655270621947923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148714906370568910024122963866707457850647529653809837847714074164158860602916004659384703574984204213786106782930381224532909646779826439108901771175912809743179752729632309247 rfl
  have hInt119 : (74551731619560402855146538805647941920984153116857365041492711022705123415515828848886049147502838032342293343765372366468005567759480533425610515391875327189058655270621947923 : Int) * 1099511627776 ≤ (544568998230 : Int) * 150523617857371535331337092238052821430618404391713836135470954893659086330574940591876922862048754621790289420420866719296233498933200610991254094176321536000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1808711486802625307214128371345363579970874737903998287756880729500225727658935932492219287064550408004182637490485494763323852153374171882352323000408726256820247270367690752 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) + ((q11EdgeS000G036082P07LogUp - q11EdgeS000G036082P07LogDown) / q11EdgeS000G036082P07LogDown)) + ((q11EdgeS000G036082P07LogK : Rat) * L2.hi))) = N3.frac (544568998230) 1099511627776 := root129_rup_cert (544568998230 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G036082P07LogPositive.lo = N3.frac (136142249557) (274877906944) := rfl
  have hBridge122 : q11EdgeS000G036082P07LogPositive.hi = N3.frac (272284499115) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (544568998228 : Int) * 274877906944 = (136142249557 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) + ((q11EdgeS000G036082P07LogK : Rat) * L2.lo))) = q11EdgeS000G036082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (544568998230 : Int) * 549755813888 = (272284499115 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G036082P07LogY * q11EdgeS000G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G036082P07LogY) * q11EdgeS000G036082P07LogP6) / ((1 : Rat) - (q11EdgeS000G036082P07LogY ^ 2))))) + ((q11EdgeS000G036082P07LogUp - q11EdgeS000G036082P07LogDown) / q11EdgeS000G036082P07LogDown)) + ((q11EdgeS000G036082P07LogK : Rat) * L2.hi))) = q11EdgeS000G036082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G036082P07LogValue : QI := ⟨((136142249557 : Rat) / 274877906944), ((272284499115 : Rat) / 549755813888)⟩
theorem q11EdgeS000G036082P07LogValue_exact : logI q11EdgeS000G036082P07LogArgument = q11EdgeS000G036082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G036082P07LogArgument q11EdgeS000G036082P07LogK q11EdgeS000G036082P07LogPositive q11EdgeS000G036082P07LogValue q11EdgeS000G036082P07LogK_exact q11EdgeS000G036082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P07LogArgument = N3.frac (1027210268950057104955390839404444462809) (625980556852892346399975699068906640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (625980556852892346399975699068906640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625980556852892346399975699068906640624 rfl
  have hInt7 : (0 : Int) * 625980556852892346399975699068906640625 < (1027210268950057104955390839404444462809 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1027210268950057104955390839404444462808 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G036082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P07LogPositive.lo = N3.frac (136142249557) (274877906944) := rfl
  have hBridge10 : q11EdgeS000G036082P07LogPositive.hi = N3.frac (272284499115) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G036082P07LogValue.lo = N3.frac (136142249557) (274877906944) := rfl
  have hBridge12 : q11EdgeS000G036082P07LogValue.hi = N3.frac (272284499115) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (136142249557 : Int) * 274877906944 = (136142249557 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS000G036082P07LogPositive.lo = q11EdgeS000G036082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272284499115 : Int) * 549755813888 = (272284499115 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G036082P07LogPositive.hi = q11EdgeS000G036082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G036082P07AtanMagnitude : Rat := ((32010001679091089947 : Rat) / 1603141121250000000)
def q11EdgeS000G036082P07AtanReduced : Rat := ((1603141121250000000 : Rat) / 32010001679091089947)
def q11EdgeS000G036082P07AtanRatio : Rat := ((1603141121250000000 : Rat) / 32010001679091089947)
def q11EdgeS000G036082P07AtanDown : Rat := ((55066298385 : Rat) / 1099511627776)
def q11EdgeS000G036082P07AtanUp : Rat := ((27533149193 : Rat) / 549755813888)
def q11EdgeS000G036082P07AtanIndex : Nat := 0
theorem q11EdgeS000G036082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G036082P07AtanArgument = q11EdgeS000G036082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G036082P07AtanArgument = N3.frac (32010001679091089947) (1603141121250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1603141121250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603141121249999999 rfl
  have hInt5 : (0 : Int) * 1603141121250000000 ≤ (32010001679091089947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32010001679091089947 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G036082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G036082P07AtanMagnitude = N3.frac (32010001679091089947) (1603141121250000000) := rfl
  have hInt8 : (1603141121250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1603141121250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32010001679091089947 : Int) * 1603141121250000000 = (32010001679091089947 : Int) * 1603141121250000000 := rfl
  have hBridge11 : q11EdgeS000G036082P07AtanArgument = q11EdgeS000G036082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G036082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G036082P07AtanMagnitude = q11EdgeS000G036082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G036082P07AtanMagnitude = N3.frac (32010001679091089947) (1603141121250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1603141121250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603141121249999999 rfl
  have hInt5 : (1 : Int) * 1603141121250000000 < (32010001679091089947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30406860557841089946 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1603141121250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1603141121250000000 * (32010001679091089947 : Int) = (1603141121250000000 : Int) * 1 * (32010001679091089947 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G036082P07AtanMagnitude) = N3.frac (1603141121250000000) (32010001679091089947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G036082P07AtanReduced = N3.frac (1603141121250000000) (32010001679091089947) := rfl
  have hInt14 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1603141121250000000 : Int) * 32010001679091089947 = (1603141121250000000 : Int) * 32010001679091089947 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G036082P07AtanMagnitude) = q11EdgeS000G036082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G036082P07AtanIndex_exact : atIdx q11EdgeS000G036082P07AtanReduced = q11EdgeS000G036082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G036082P07AtanReduced = N3.frac (1603141121250000000) (32010001679091089947) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (32010001679091089947 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32010001679091089946 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1603141121250000000 : Int) * 8 < (1 : Int) * 32010001679091089947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19184872709091089946 rfl
  have hBridge13 : q11EdgeS000G036082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G036082P07AtanIndex]
theorem q11EdgeS000G036082P07AtanRatio_exact : (q11EdgeS000G036082P07AtanReduced - (q11EdgeS000G036082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G036082P07AtanReduced * ((q11EdgeS000G036082P07AtanIndex : Rat) / 4)) = q11EdgeS000G036082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G036082P07AtanReduced = N3.frac (1603141121250000000) (32010001679091089947) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G036082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G036082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G036082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G036082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1603141121250000000 : Int) * 1 - (0 : Int) * 32010001679091089947) * (32010001679091089947 : Int) = (1603141121250000000 : Int) * 32010001679091089947 * 1 := rfl
  have hBridge16 : (q11EdgeS000G036082P07AtanReduced - ((q11EdgeS000G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1603141121250000000) (32010001679091089947) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1603141121250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 32010001679091089947 * 1 := rfl
  have hBridge22 : (q11EdgeS000G036082P07AtanReduced * ((q11EdgeS000G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G036082P07AtanReduced * ((q11EdgeS000G036082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1603141121250000000 : Int) * 1 * (32010001679091089947 : Int) = (1603141121250000000 : Int) * 32010001679091089947 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P07AtanReduced - ((q11EdgeS000G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P07AtanReduced * ((q11EdgeS000G036082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1603141121250000000) (32010001679091089947) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G036082P07AtanRatio = N3.frac (1603141121250000000) (32010001679091089947) := rfl
  have hInt35 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (32010001679091089947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1603141121250000000 : Int) * 32010001679091089947 = (1603141121250000000 : Int) * 32010001679091089947 := rfl
  have hBridge38 : ((q11EdgeS000G036082P07AtanReduced - ((q11EdgeS000G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G036082P07AtanReduced * ((q11EdgeS000G036082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G036082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G036082P07AtanDown_exact : rdn q11EdgeS000G036082P07AtanRatio = q11EdgeS000G036082P07AtanDown := by
  have hBridge1 : q11EdgeS000G036082P07AtanRatio = N3.frac (1603141121250000000) (32010001679091089947) := rfl
  have hInt2 : 0 < (32010001679091089947 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (55066298385 : Int) * 32010001679091089947 ≤ (1603141121250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15048309223624164405 rfl
  have hInt4 : (1603141121250000000 : Int) * 1099511627776 < ((55066298385 : Int)+1) * 32010001679091089947 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16961692455466925541 rfl
  have hBridge5 : (rdn q11EdgeS000G036082P07AtanRatio) = N3.frac (55066298385) 1099511627776 := root129_rdn_cert (55066298385 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55066298385 : Int) * 1099511627776 = (55066298385 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G036082P07AtanRatio) = q11EdgeS000G036082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G036082P07AtanUp_exact : rup q11EdgeS000G036082P07AtanRatio = q11EdgeS000G036082P07AtanUp := by
  have hBridge1 : q11EdgeS000G036082P07AtanRatio = N3.frac (1603141121250000000) (32010001679091089947) := rfl
  have hInt2 : 0 < (32010001679091089947 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((55066298386 : Int)-1) * 32010001679091089947 < (1603141121250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15048309223624164404 rfl
  have hInt4 : (1603141121250000000 : Int) * 1099511627776 ≤ (55066298386 : Int) * 32010001679091089947 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16961692455466925542 rfl
  have hBridge5 : (rup q11EdgeS000G036082P07AtanRatio) = N3.frac (55066298386) 1099511627776 := root129_rup_cert (55066298386 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G036082P07AtanUp = N3.frac (27533149193) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (55066298386 : Int) * 549755813888 = (27533149193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G036082P07AtanRatio) = q11EdgeS000G036082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G036082P07AtanH0 : Rat := ((28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311 : Rat) / (11 * 2 ^ 400))
def q11EdgeS000G036082P07AtanH1 : Rat := ((23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051 : Rat) / (33 * 2 ^ 320))
def q11EdgeS000G036082P07AtanH2 : Rat := ((19400564945689273324772201214098813580865267619710455886773888499808240411 : Rat) / (55 * 2 ^ 240))
def q11EdgeS000G036082P07AtanH3 : Rat := ((16045219227230197569425994321062640140173107514311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS000G036082P07AtanH4 : Rat := ((13270893340800488239293911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G036082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G036082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G036082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G036082P07AtanP1 : Rat := ((3032297217825853608225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G036082P07AtanP2 : Rat := ((9194826417234412285422185801868251787650625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G036082P07AtanP3 : Rat := ((27881446563371569783391892388615194008287525840714700151926390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G036082P07AtanP4 : Rat := ((84544832843071818437993465137357911283594111425417424330488033214309756007257062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G036082P07AtanP5 : Rat := ((256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G036082P07AtanP6 : Rat := ((777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G036082P07AtanH6_exact : hsum (-q11EdgeS000G036082P07AtanDown ^ 2) 6 0 = q11EdgeS000G036082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge8 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (-3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G036082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G036082P07AtanH5_exact : hsum (-q11EdgeS000G036082P07AtanDown ^ 2) 5 1 = q11EdgeS000G036082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge8 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (-3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3032297217825853608225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH6)) = q11EdgeS000G036082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P07AtanDown ^ 2) 5 0 q11EdgeS000G036082P07AtanH6 q11EdgeS000G036082P07AtanH5 q11EdgeS000G036082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_38ad11941162b43d : q11EdgeS000G036082P07AtanH4 = N3.frac (13270893340800488239293911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanH4_exact : hsum (-q11EdgeS000G036082P07AtanDown ^ 2) 4 2 = q11EdgeS000G036082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge8 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (-3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P07AtanH4 = N3.frac (13270893340800488239293911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38ad11941162b43d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3032297217825853608225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3032297217825853608225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH5) = N3.frac (-3032297217825853608225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3032297217825853608225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13270893340800488239293911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH5)) = N3.frac (13270893340800488239293911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13270893340800488239293911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13270893340800488239293911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH5)) = q11EdgeS000G036082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P07AtanDown ^ 2) 4 1 q11EdgeS000G036082P07AtanH5 q11EdgeS000G036082P07AtanH4 q11EdgeS000G036082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a8f52ef91e5e0fa3 : q11EdgeS000G036082P07AtanH3 = N3.frac (16045219227230197569425994321062640140173107514311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanH3_exact : hsum (-q11EdgeS000G036082P07AtanDown ^ 2) 3 3 = q11EdgeS000G036082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge8 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (-3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P07AtanH3 = N3.frac (16045219227230197569425994321062640140173107514311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8f52ef91e5e0fa3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P07AtanH4 = N3.frac (13270893340800488239293911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_38ad11941162b43d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3032297217825853608225 : Int) * (13270893340800488239293911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-4471254772819218687791262688067582291735779775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH4) = N3.frac (-4471254772819218687791262688067582291735779775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-4471254772819218687791262688067582291735779775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16045219227230197569425994321062640140173107514311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH4)) = N3.frac (16045219227230197569425994321062640140173107514311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16045219227230197569425994321062640140173107514311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16045219227230197569425994321062640140173107514311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH4)) = q11EdgeS000G036082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P07AtanDown ^ 2) 3 2 q11EdgeS000G036082P07AtanH4 q11EdgeS000G036082P07AtanH3 q11EdgeS000G036082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8e40b930e9bc9883 : q11EdgeS000G036082P07AtanH2 = N3.frac (19400564945689273324772201214098813580865267619710455886773888499808240411) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanH2_exact : hsum (-q11EdgeS000G036082P07AtanDown ^ 2) 2 4 = q11EdgeS000G036082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge8 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (-3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P07AtanH2 = N3.frac (19400564945689273324772201214098813580865267619710455886773888499808240411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e40b930e9bc9883
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P07AtanH3 = N3.frac (16045219227230197569425994321062640140173107514311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a8f52ef91e5e0fa3
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3032297217825853608225 : Int) * (16045219227230197569425994321062640140173107514311 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-6950553374590860128814258814658018647411049184270530512755942882115425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH3) = N3.frac (-6950553374590860128814258814658018647411049184270530512755942882115425) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-6950553374590860128814258814658018647411049184270530512755942882115425 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19400564945689273324772201214098813580865267619710455886773888499808240411 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH3)) = N3.frac (19400564945689273324772201214098813580865267619710455886773888499808240411) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19400564945689273324772201214098813580865267619710455886773888499808240411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19400564945689273324772201214098813580865267619710455886773888499808240411 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH3)) = q11EdgeS000G036082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P07AtanDown ^ 2) 2 3 q11EdgeS000G036082P07AtanH3 q11EdgeS000G036082P07AtanH2 q11EdgeS000G036082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cbff635fbcca8090 : q11EdgeS000G036082P07AtanH1 = N3.frac (23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051) (((33 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanH1_exact : hsum (-q11EdgeS000G036082P07AtanDown ^ 2) 1 5 = q11EdgeS000G036082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge8 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (-3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P07AtanH1 = N3.frac (23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cbff635fbcca8090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P07AtanH2 = N3.frac (19400564945689273324772201214098813580865267619710455886773888499808240411) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_8e40b930e9bc9883
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3032297217825853608225 : Int) * (19400564945689273324772201214098813580865267619710455886773888499808240411 : Int) * (((11 * 2 ^ 320 : Nat) : Int) : Int) = (-11765655821812673242292004087083443646619757278531488762516773266017748060844540750202521396095 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH2) = N3.frac (-11765655821812673242292004087083443646619757278531488762516773266017748060844540750202521396095) (((11 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 320 : Nat) : Int) + (-11765655821812673242292004087083443646619757278531488762516773266017748060844540750202521396095 : Int) * 3) * (((33 * 2 ^ 320 : Nat) : Int) : Int) = (23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051 : Int) * 3 * ((11 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH2)) = N3.frac (23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051) (((33 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051 : Int) * ((33 * 2 ^ 320 : Nat) : Int) = (23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051 : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH2)) = q11EdgeS000G036082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P07AtanDown ^ 2) 1 4 q11EdgeS000G036082P07AtanH2 q11EdgeS000G036082P07AtanH1 q11EdgeS000G036082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_21185286505631a6 : q11EdgeS000G036082P07AtanH0 = N3.frac (28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311) (((11 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanH0_exact : hsum (-q11EdgeS000G036082P07AtanDown ^ 2) 0 6 = q11EdgeS000G036082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge8 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (-3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G036082P07AtanH0 = N3.frac (28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21185286505631a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G036082P07AtanH1 = N3.frac (23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051) (((33 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cbff635fbcca8090
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3032297217825853608225 : Int) * (23460560427664572886618362755603822929689890474087586003129907366246363739404512428001975392114051 : Int) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (-23713130704480867551251318184443734041505604187566328059956420053833829548396860780381774351174069166300371743023889825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((33 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH1) = N3.frac (-23713130704480867551251318184443734041505604187566328059956420053833829548396860780381774351174069166300371743023889825) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 400 : Nat) : Int) + (-23713130704480867551251318184443734041505604187566328059956420053833829548396860780381774351174069166300371743023889825 : Int) * 1) * (((11 * 2 ^ 400 : Nat) : Int) : Int) = (28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311 : Int) * 1 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH1)) = N3.frac (28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311) (((11 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311 : Int) * ((11 * 2 ^ 400 : Nat) : Int) = (28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311 : Int) * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G036082P07AtanDown ^ 2)) * q11EdgeS000G036082P07AtanH1)) = q11EdgeS000G036082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G036082P07AtanDown ^ 2) 0 5 q11EdgeS000G036082P07AtanH1 q11EdgeS000G036082P07AtanH0 q11EdgeS000G036082P07AtanH1_exact hBridge33
theorem q11EdgeS000G036082P07AtanP0_exact : (q11EdgeS000G036082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G036082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G036082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b174ba2bf32dd8f : q11EdgeS000G036082P07AtanP1 = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanP1_exact : (q11EdgeS000G036082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G036082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G036082P07AtanP1 = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b174ba2bf32dd8f
  have hBridge2 : q11EdgeS000G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge10 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3032297217825853608225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P07AtanP0 * (q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3032297217825853608225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3032297217825853608225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P07AtanP0 * (q11EdgeS000G036082P07AtanDown ^ 2)) = q11EdgeS000G036082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07AtanDown ^ 2) 0 q11EdgeS000G036082P07AtanP0 q11EdgeS000G036082P07AtanP1 q11EdgeS000G036082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ef98ea2b55d87283 : q11EdgeS000G036082P07AtanP2 = N3.frac (9194826417234412285422185801868251787650625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanP2_exact : (q11EdgeS000G036082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G036082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G036082P07AtanP2 = N3.frac (9194826417234412285422185801868251787650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef98ea2b55d87283
  have hBridge2 : q11EdgeS000G036082P07AtanP1 = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b174ba2bf32dd8f
  have hBridge3 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge10 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3032297217825853608225 : Int) * (3032297217825853608225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9194826417234412285422185801868251787650625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P07AtanP1 * (q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (9194826417234412285422185801868251787650625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9194826417234412285422185801868251787650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9194826417234412285422185801868251787650625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P07AtanP1 * (q11EdgeS000G036082P07AtanDown ^ 2)) = q11EdgeS000G036082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07AtanDown ^ 2) 1 q11EdgeS000G036082P07AtanP1 q11EdgeS000G036082P07AtanP2 q11EdgeS000G036082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_94c214a34ccf2a63 : q11EdgeS000G036082P07AtanP3 = N3.frac (27881446563371569783391892388615194008287525840714700151926390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanP3_exact : (q11EdgeS000G036082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G036082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G036082P07AtanP3 = N3.frac (27881446563371569783391892388615194008287525840714700151926390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_94c214a34ccf2a63
  have hBridge2 : q11EdgeS000G036082P07AtanP2 = N3.frac (9194826417234412285422185801868251787650625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ef98ea2b55d87283
  have hBridge3 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge10 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9194826417234412285422185801868251787650625 : Int) * (3032297217825853608225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (27881446563371569783391892388615194008287525840714700151926390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P07AtanP2 * (q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (27881446563371569783391892388615194008287525840714700151926390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27881446563371569783391892388615194008287525840714700151926390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (27881446563371569783391892388615194008287525840714700151926390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P07AtanP2 * (q11EdgeS000G036082P07AtanDown ^ 2)) = q11EdgeS000G036082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07AtanDown ^ 2) 2 q11EdgeS000G036082P07AtanP2 q11EdgeS000G036082P07AtanP3 q11EdgeS000G036082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d5890170b57d7695 : q11EdgeS000G036082P07AtanP4 = N3.frac (84544832843071818437993465137357911283594111425417424330488033214309756007257062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanP4_exact : (q11EdgeS000G036082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G036082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G036082P07AtanP4 = N3.frac (84544832843071818437993465137357911283594111425417424330488033214309756007257062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5890170b57d7695
  have hBridge2 : q11EdgeS000G036082P07AtanP3 = N3.frac (27881446563371569783391892388615194008287525840714700151926390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_94c214a34ccf2a63
  have hBridge3 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge10 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (27881446563371569783391892388615194008287525840714700151926390625 : Int) * (3032297217825853608225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (84544832843071818437993465137357911283594111425417424330488033214309756007257062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P07AtanP3 * (q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (84544832843071818437993465137357911283594111425417424330488033214309756007257062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84544832843071818437993465137357911283594111425417424330488033214309756007257062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (84544832843071818437993465137357911283594111425417424330488033214309756007257062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P07AtanP3 * (q11EdgeS000G036082P07AtanDown ^ 2)) = q11EdgeS000G036082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07AtanDown ^ 2) 3 q11EdgeS000G036082P07AtanP3 q11EdgeS000G036082P07AtanP4 q11EdgeS000G036082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5cac07268cabe502 : q11EdgeS000G036082P07AtanP5 = N3.frac (256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanP5_exact : (q11EdgeS000G036082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G036082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G036082P07AtanP5 = N3.frac (256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cac07268cabe502
  have hBridge2 : q11EdgeS000G036082P07AtanP4 = N3.frac (84544832843071818437993465137357911283594111425417424330488033214309756007257062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5890170b57d7695
  have hBridge3 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge10 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84544832843071818437993465137357911283594111425417424330488033214309756007257062890625 : Int) * (3032297217825853608225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P07AtanP4 * (q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P07AtanP4 * (q11EdgeS000G036082P07AtanDown ^ 2)) = q11EdgeS000G036082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07AtanDown ^ 2) 4 q11EdgeS000G036082P07AtanP4 q11EdgeS000G036082P07AtanP5 q11EdgeS000G036082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_509ede91ff8e6d41 : q11EdgeS000G036082P07AtanP6 = N3.frac (777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanP6_exact : (q11EdgeS000G036082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G036082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G036082P07AtanP6 = N3.frac (777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_509ede91ff8e6d41
  have hBridge2 : q11EdgeS000G036082P07AtanP5 = N3.frac (256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5cac07268cabe502
  have hBridge3 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (55066298385 : Int) * (55066298385 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3032297217825853608225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G036082P07AtanDown ^ 2) = (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanDown) := pow_two q11EdgeS000G036082P07AtanDown
  have hBridge10 : (q11EdgeS000G036082P07AtanDown ^ 2) = N3.frac (3032297217825853608225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (256365061411598528040887217850025903730833098109686797027690629227674484821975980308248777563963404775390625 : Int) * (3032297217825853608225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G036082P07AtanP5 * (q11EdgeS000G036082P07AtanDown ^ 2)) = N3.frac (777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G036082P07AtanP5 * (q11EdgeS000G036082P07AtanDown ^ 2)) = q11EdgeS000G036082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G036082P07AtanDown ^ 2) 5 q11EdgeS000G036082P07AtanP5 q11EdgeS000G036082P07AtanP6 q11EdgeS000G036082P07AtanP5_exact hBridge19
def q11EdgeS000G036082P07AtanSeries : QI := ⟨((24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Rat) / (143 * 2 ^ 520)), ((24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS000G036082P07AtanShifted : QI := ⟨((24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Rat) / (143 * 2 ^ 520)), ((24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Rat) / (143 * 2 ^ 520))⟩
def q11EdgeS000G036082P07AtanPositive : QI := ⟨((71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989 : Rat) / (13637542724609375 * 2 ^ 520)), ((71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS000G036082P07AtanValue : QI := ⟨((1672088498779 : Rat) / 1099511627776), ((1672088498781 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_c954c3536a104828 : q11EdgeS000G036082P07AtanSeries.lo = N3.frac (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8374e3e273f16864 : q11EdgeS000G036082P07AtanSeries.hi = N3.frac (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanSeries_exact : atser q11EdgeS000G036082P07AtanRatio = q11EdgeS000G036082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G036082P07AtanRatio q11EdgeS000G036082P07AtanDown q11EdgeS000G036082P07AtanUp q11EdgeS000G036082P07AtanH0 q11EdgeS000G036082P07AtanP6 q11EdgeS000G036082P07AtanSeries
    q11EdgeS000G036082P07AtanDown_exact q11EdgeS000G036082P07AtanUp_exact q11EdgeS000G036082P07AtanH0_exact q11EdgeS000G036082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P07AtanDown = N3.frac (55066298385) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G036082P07AtanUp = N3.frac (27533149193) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G036082P07AtanH0 = N3.frac (28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311) (((11 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21185286505631a6
  have hBridge7 : q11EdgeS000G036082P07AtanP6 = N3.frac (777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_509ede91ff8e6d41
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (55066298385 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55066298385 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G036082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (55066298385 : Int) * (28381035528251513618663859573848686883585258116933892313077296501893290012636856280145717111730342076628634519957198537311 : Int) * (((11 * 2 ^ 440 : Nat) : Int) : Int) = (1562838570873983946253235196309290734771941582054324935431372246742372625265201548570865209754343400449752923311074332084253081542735 : Int) * 1099511627776 * ((11 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanH0) = N3.frac (1562838570873983946253235196309290734771941582054324935431372246742372625265201548570865209754343400449752923311074332084253081542735) (((11 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (55066298385 : Int) * (777375062466144319089271129145171820452640639995316238627850435094017711094282123845546430462707072472406105841003168340087890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (42807167146818717035442455449673901447138755243159448998717075030039254807592464299050383393231081267615334303136571835545664942281494140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanP6) = N3.frac (42807167146818717035442455449673901447138755243159448998717075030039254807592464299050383393231081267615334303136571835545664942281494140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (42807167146818717035442455449673901447138755243159448998717075030039254807592464299050383393231081267615334303136571835545664942281494140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (42807167146818717035442455449673901447138755243159448998717075030039254807592464299050383393231081267615334303136571835545664942281494140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanP6) / (13 : Rat)) = N3.frac (42807167146818717035442455449673901447138755243159448998717075030039254807592464299050383393231081267615334303136571835545664942281494140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : ((1562838570873983946253235196309290734771941582054324935431372246742372625265201548570865209754343400449752923311074332084253081542735 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (42807167146818717035442455449673901447138755243159448998717075030039254807592464299050383393231081267615334303136571835545664942281494140625 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanH0) - ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanP6) / (13 : Rat))) = N3.frac (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt37 : ((1562838570873983946253235196309290734771941582054324935431372246742372625265201548570865209754343400449752923311074332084253081542735 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (42807167146818717035442455449673901447138755243159448998717075030039254807592464299050383393231081267615334303136571835545664942281494140625 : Int) * ((11 * 2 ^ 440 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (24561626702849428468298746970082850214769880066139598043630703725611120892877359963783675592540339814404695888066654364563598439395187371720299082307797154555 : Int) * ((11 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanH0) + ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanP6) / (13 : Rat))) = N3.frac (24561626702849428468298746970082850214769880066139598043630703725611120892877359963783675592540339814404695888066654364563598439395187371720299082307797154555) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((27533149193 : Int) * 1099511627776 - (55066298385 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G036082P07AtanUp - q11EdgeS000G036082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt47 : ((24561626702849428468298746970082850214769880066139598043630703725611120892877359963783675592540339814404695888066654364563598439395187371720299082307797154555 : Int) * 1099511627776 + (1 : Int) * ((143 * 2 ^ 520 : Nat) : Int)) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Int) * ((143 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanH0) + ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P07AtanUp - q11EdgeS000G036082P07AtanDown)) = N3.frac (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G036082P07AtanSeries.lo = N3.frac (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c954c3536a104828
  have hBridge52 : q11EdgeS000G036082P07AtanSeries.hi = N3.frac (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8374e3e273f16864
  have hInt53 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt54 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt55 : (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanH0) - ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanP6) / (13 : Rat))) = q11EdgeS000G036082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt58 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt59 : (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanH0) + ((q11EdgeS000G036082P07AtanDown * q11EdgeS000G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G036082P07AtanUp - q11EdgeS000G036082P07AtanDown)) = q11EdgeS000G036082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6b3fb8ca730c2d82 : q11EdgeS000G036082P07AtanShifted.lo = N3.frac (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d910e91350e23c6d : q11EdgeS000G036082P07AtanShifted.hi = N3.frac (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723) (((143 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanShifted_exact : atanS q11EdgeS000G036082P07AtanReduced = q11EdgeS000G036082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G036082P07AtanReduced q11EdgeS000G036082P07AtanRatio q11EdgeS000G036082P07AtanIndex q11EdgeS000G036082P07AtanSeries q11EdgeS000G036082P07AtanShifted
    q11EdgeS000G036082P07AtanIndex_exact q11EdgeS000G036082P07AtanRatio_exact q11EdgeS000G036082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P07AtanSeries.lo = N3.frac (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c954c3536a104828
  have hBridge5 : q11EdgeS000G036082P07AtanSeries.hi = N3.frac (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8374e3e273f16864
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt8 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt9 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G036082P07AtanSeries.lo) = N3.frac (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt13 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt14 : ((0 : Int) * ((143 * 2 ^ 520 : Nat) : Int) + (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Int) * 1) * (((143 * 2 ^ 520 : Nat) : Int) : Int) = (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Int) * 1 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G036082P07AtanSeries.hi) = N3.frac (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723) (((143 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G036082P07AtanShifted.lo = N3.frac (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b3fb8ca730c2d82
  have hBridge17 : q11EdgeS000G036082P07AtanShifted.hi = N3.frac (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d910e91350e23c6d
  have hInt18 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt19 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt20 : (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G036082P07AtanSeries.lo) = q11EdgeS000G036082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt23 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt24 : (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Int) * ((143 * 2 ^ 520 : Nat) : Int) = (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Int) * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G036082P07AtanSeries.hi) = q11EdgeS000G036082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G036082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6626dbb059596ecb : q11EdgeS000G036082P07AtanPositive.lo = N3.frac (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d46cfa03c459aa21 : q11EdgeS000G036082P07AtanPositive.hi = N3.frac (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G036082P07AtanPositive_exact : atanP q11EdgeS000G036082P07AtanMagnitude = q11EdgeS000G036082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G036082P07AtanMagnitude q11EdgeS000G036082P07AtanReduced q11EdgeS000G036082P07AtanShifted q11EdgeS000G036082P07AtanPositive
    q11EdgeS000G036082P07AtanReduced_exact q11EdgeS000G036082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P07AtanMagnitude = N3.frac (32010001679091089947) (1603141121250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1603141121250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603141121249999999 rfl
  have hInt7 : (1 : Int) * 1603141121250000000 < (32010001679091089947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30406860557841089946 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G036082P07AtanShifted.lo = N3.frac (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6b3fb8ca730c2d82
  have hBridge24 : q11EdgeS000G036082P07AtanShifted.hi = N3.frac (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723) (((143 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d910e91350e23c6d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (24561626703295838510993933859170418618630302847861647578031794600183980338103788122434902076217543587142775239942509615713959586469236432242437307106596649723 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989 : Int) * 100000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P07AtanShifted.hi) = N3.frac (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((143 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 143 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 142)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((143 * 2 ^ 520 : Nat) : Int) - (24561626702849427526541069740071075435035860173313766206578088376103242921101709302920069825506125235296261236982866477026243770390606989715670352114926060805 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123 : Int) * 200000000000000000000 * ((143 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P07AtanShifted.lo) = N3.frac (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G036082P07AtanPositive.lo = N3.frac (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6626dbb059596ecb
  have hBridge46 : q11EdgeS000G036082P07AtanPositive.hi = N3.frac (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d46cfa03c459aa21
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G036082P07AtanShifted.hi) = q11EdgeS000G036082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G036082P07AtanShifted.lo) = q11EdgeS000G036082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G036082P07AtanValue_exact : atanI q11EdgeS000G036082P07AtanArgument = q11EdgeS000G036082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G036082P07AtanArgument q11EdgeS000G036082P07AtanMagnitude q11EdgeS000G036082P07AtanPositive q11EdgeS000G036082P07AtanValue
    q11EdgeS000G036082P07AtanMagnitude_exact q11EdgeS000G036082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P07AtanArgument = N3.frac (32010001679091089947) (1603141121250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1603141121250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1603141121249999999 rfl
  have hInt7 : (0 : Int) * 1603141121250000000 ≤ (32010001679091089947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32010001679091089947 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G036082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G036082P07AtanPositive.lo = N3.frac (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6626dbb059596ecb
  have hBridge10 : q11EdgeS000G036082P07AtanPositive.hi = N3.frac (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d46cfa03c459aa21
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1672088498779 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37776668579492234099377243959100579122080850455623051126467663512806111051210599094861693202290599689269425288917407402418198397340815817944065893741049269843059503964094464 rfl
  have hInt13 : (71185788929979763684188075702511983798455079101664957693359549722421043106612276332277032079589191183900064799715483388232611952452048329120098506480596479397499275791999989 : Int) * 1099511627776 < ((1672088498779 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9032817113422594641811368705534088754617130802792775363143403050968602237376247039969069117969829757988254294106701613013608371265345302718532050787027530156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS000G036082P07AtanPositive.lo) = N3.frac (1672088498779) 1099511627776 := root129_rdn_cert (1672088498779 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1672088498781 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37776767587279919060930752199301346075692957219898045565894560139431796541179336786637658034860324203895379114129804431270281462476886175390339835952336338188546876477800447 rfl
  have hInt17 : (71185788930022336753465555759522256411665802235726721404013572830319943052907118051539504607930110715768077139736246131428345904726474202807369440175585616005717966198234123 : Int) * 1099511627776 ≤ (1672088498781 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9032718105634909680257860465333321801005024038517780923716506424342916747407509348193104285400105243362300468894304584161525306129274945272258108575740461811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS000G036082P07AtanPositive.hi) = N3.frac (1672088498781) 1099511627776 := root129_rup_cert (1672088498781 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G036082P07AtanValue.lo = N3.frac (1672088498779) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G036082P07AtanValue.hi = N3.frac (1672088498781) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1672088498779 : Int) * 1099511627776 = (1672088498779 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G036082P07AtanPositive.lo) = q11EdgeS000G036082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1672088498781 : Int) * 1099511627776 = (1672088498781 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G036082P07AtanPositive.hi) = q11EdgeS000G036082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G036082P07 : EV := ⟨⟨((-951212036321 : Rat) / 1099511627776), ((-475606018159 : Rat) / 549755813888)⟩, ⟨((136142249557 : Rat) / 549755813888), ((272284499115 : Rat) / 1099511627776)⟩, ⟨((1672088498779 : Rat) / 1099511627776), ((1672088498781 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G036082P07AtU_exact : edge q11EdgeS000G036082P07U q11EdgeS000G036082Y = q11EdgeS000G036082P07 := by
  refine q11Edge082_exact q11EdgeS000G036082P07U q11EdgeS000G036082Y q11EdgeS000G036082P07LogArgument q11EdgeS000G036082P07AtanArgument q11EdgeS000G036082P07LogValue q11EdgeS000G036082P07AtanValue q11EdgeS000G036082P07
    q11EdgeS000G036082P07LogArgument_exact q11EdgeS000G036082P07AtanArgument_exact q11EdgeS000G036082P07LogValue_exact q11EdgeS000G036082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G036082P07U = N3.frac (32010001679091089947) (25019603451151905625) := rfl
  have hBridge5 : q11EdgeS000G036082Y = N3.frac (2565025794000000) (40031365521843049) := rfl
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
  have hInt17 : 0 < (25019603451151905625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25019603451151905624 rfl
  have hInt18 : (0 : Int) * 25019603451151905625 ≤ (32010001679091089947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32010001679091089947 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G036082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40031365521843049 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40031365521843048 rfl
  have hInt22 : (0 : Int) * 40031365521843049 ≤ (2565025794000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2565025794000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G036082P07LogValue.lo = N3.frac (136142249557) (274877906944) := rfl
  have hBridge25 : q11EdgeS000G036082P07LogValue.hi = N3.frac (272284499115) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (136142249557 : Int) * (549755813888 : Int) = (136142249557 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.lo) = N3.frac (136142249557) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272284499115 : Int) * (1099511627776 : Int) = (272284499115 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.hi) = N3.frac (272284499115) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G036082P07AtanValue.lo = N3.frac (1672088498779) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G036082P07AtanValue.hi = N3.frac (1672088498781) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((136142249557 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-413613564331 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.lo) - (1 : Rat)) = N3.frac (-413613564331) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (25019603451151905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13754672458443029527994040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (32010001679091089947 : Int) * (-413613564331 : Int) * (13754672458443029527994040320000 : Int) = (-13239770888730160549402391880457 : Int) * 25019603451151905625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS000G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.lo) - (1 : Rat))) = N3.frac (-13239770888730160549402391880457) (13754672458443029527994040320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2565025794000000 : Int) * (1672088498779 : Int) * (343866811461075738199851008 : Int) = (33507422884522441449421875 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G036082Y * q11EdgeS000G036082P07AtanValue.lo) = N3.frac (33507422884522441449421875) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13754672458443029527994040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13754672458443029527994040320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-13239770888730160549402391880457 : Int) * 343866811461075738199851008 + (33507422884522441449421875 : Int) * 13754672458443029527994040320000) * (13754672458443029527994040320000 : Int) = (-11899473973349262891425516880457 : Int) * 13754672458443029527994040320000 * 343866811461075738199851008 := rfl
  have hBridge57 : ((q11EdgeS000G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P07AtanValue.lo)) = N3.frac (-11899473973349262891425516880457) (13754672458443029527994040320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272284499115 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-827227128661 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.hi) - (1 : Rat)) = N3.frac (-827227128661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (25019603451151905625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (27509344916886059055988080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (32010001679091089947 : Int) * (-827227128661 : Int) * (27509344916886059055988080640000 : Int) = (-26479541777428311097125692670967 : Int) * 25019603451151905625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.hi) - (1 : Rat))) = N3.frac (-26479541777428311097125692670967) (27509344916886059055988080640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40031365521843049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2565025794000000 : Int) * (1672088498781 : Int) * (343866811461075738199851008 : Int) = (33507422884562519977453125 : Int) * 40031365521843049 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G036082Y * q11EdgeS000G036082P07AtanValue.hi) = N3.frac (33507422884562519977453125) (343866811461075738199851008) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (27509344916886059055988080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343866811461075738199851008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27509344916886059055988080640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-26479541777428311097125692670967 : Int) * 343866811461075738199851008 + (33507422884562519977453125 : Int) * 27509344916886059055988080640000) * (27509344916886059055988080640000 : Int) = (-23798947946663309498929442670967 : Int) * 27509344916886059055988080640000 * 343866811461075738199851008 := rfl
  have hBridge77 : ((q11EdgeS000G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P07AtanValue.hi)) = N3.frac (-23798947946663309498929442670967) (27509344916886059055988080640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13754672458443029527994040320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-951212036321 : Int) * 13754672458443029527994040320000 ≤ (-11899473973349262891425516880457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8574882170520148845936789946368 rfl
  have hInt80 : (-11899473973349262891425516880457 : Int) * 1099511627776 < ((-951212036321 : Int)+1) * 13754672458443029527994040320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5179790287922880682057250373631 rfl
  have hBridge81 : (rdn ((q11EdgeS000G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P07AtanValue.lo))) = N3.frac (-951212036321) 1099511627776 := root129_rdn_cert (-951212036321 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27509344916886059055988080640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-951212036318 : Int)-1) * 27509344916886059055988080640000 < (-23798947946663309498929442670967 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 851788166118575639381418180607 rfl
  have hInt84 : (-23798947946663309498929442670967 : Int) * 1099511627776 ≤ (-951212036318 : Int) * 27509344916886059055988080640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26657556750767483416606662459392 rfl
  have hBridge85 : (rup ((q11EdgeS000G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P07AtanValue.hi))) = N3.frac (-951212036318) 1099511627776 := root129_rup_cert (-951212036318 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G036082P07.g.lo = N3.frac (-951212036321) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-951212036321 : Int) * 1099511627776 = (-951212036321 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P07AtanValue.lo))) = q11EdgeS000G036082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G036082P07.g.hi = N3.frac (-475606018159) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-951212036318 : Int) * 549755813888 = (-475606018159 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G036082Y * q11EdgeS000G036082P07AtanValue.hi))) = q11EdgeS000G036082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G036082P07.l.lo = N3.frac (136142249557) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (136142249557 : Int) * 549755813888 = (136142249557 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.lo) = q11EdgeS000G036082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G036082P07.l.hi = N3.frac (272284499115) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272284499115 : Int) * 1099511627776 = (272284499115 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G036082P07LogValue.hi) = q11EdgeS000G036082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G036082P07.a.lo = N3.frac (1672088498779) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1672088498779 : Int) * 1099511627776 = (1672088498779 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G036082P07AtanValue.lo = q11EdgeS000G036082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G036082P07.a.hi = N3.frac (1672088498781) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1672088498781 : Int) * 1099511627776 = (1672088498781 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G036082P07AtanValue.hi = q11EdgeS000G036082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G036082P07_exact : edge (q11EdgeS000G036082X - pinnedEdge 7) q11EdgeS000G036082Y = q11EdgeS000G036082P07 := by
  rw [q11EdgeS000G036082P07U_exact]
  exact q11EdgeS000G036082P07AtU_exact

end Li2Lean.P0.Q11Data
end
