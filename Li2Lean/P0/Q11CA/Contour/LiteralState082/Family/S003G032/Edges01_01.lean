/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G032.Coordinates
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
def q11EdgeS003G032082P01U : Rat := ((1256217334951709090903 : Rat) / 650528684402686422500)
def q11EdgeS003G032082P01LogArgument : Rat := ((1661753851305754388386367068911414717355409 : Rat) / 423187569230689993149342334865848506250000)
def q11EdgeS003G032082P01AtanArgument : Rat := ((1256217334951709090903 : Rat) / 289260883412500000000)
theorem q11EdgeS003G032082P01U_exact : q11EdgeS003G032082X - pinnedEdge 1 = q11EdgeS003G032082P01U := by
  have hBridge1 : q11EdgeS003G032082X = N3.frac (3000331183205432998681) (1301057368805372845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1301057368805372845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000331183205432998681 : Int) * 32 - (12 : Int) * 1301057368805372845000) * (650528684402686422500 : Int) = (1256217334951709090903 : Int) * 1301057368805372845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G032082X - pinnedEdge 1) = N3.frac (1256217334951709090903) (650528684402686422500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G032082P01U = N3.frac (1256217334951709090903) (650528684402686422500) := rfl
  have hInt9 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1256217334951709090903 : Int) * 650528684402686422500 = (1256217334951709090903 : Int) * 650528684402686422500 := rfl
  have hBridge12 : (q11EdgeS003G032082X - pinnedEdge 1) = q11EdgeS003G032082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G032082P01LogArgument_exact : q11EdgeS003G032082P01U ^ 2 + q11EdgeS003G032082Y ^ 2 = q11EdgeS003G032082P01LogArgument := by
  have hBridge1 : q11EdgeS003G032082P01U = N3.frac (1256217334951709090903) (650528684402686422500) := rfl
  have hInt2 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1256217334951709090903 : Int) * (1256217334951709090903 : Int) * (423187569230689993149342334865848506250000 : Int) = (1578081992633174470741210818911414717355409 : Int) * 650528684402686422500 * 650528684402686422500 := rfl
  have hBridge6 : (q11EdgeS003G032082P01U * q11EdgeS003G032082P01U) = N3.frac (1578081992633174470741210818911414717355409) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01U ^ 2) = (q11EdgeS003G032082P01U * q11EdgeS003G032082P01U) := pow_two q11EdgeS003G032082P01U
  have hBridge8 : (q11EdgeS003G032082P01U ^ 2) = N3.frac (1578081992633174470741210818911414717355409) (423187569230689993149342334865848506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt10 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (115704353365000000 : Int) * (115704353365000000 : Int) * (67710011076910398903894773578535761 : Int) = (13387497387612786823225000000000000 : Int) * 260211473761074569 * 260211473761074569 := rfl
  have hBridge14 : (q11EdgeS003G032082Y * q11EdgeS003G032082Y) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G032082Y ^ 2) = (q11EdgeS003G032082Y * q11EdgeS003G032082Y) := pow_two q11EdgeS003G032082Y
  have hBridge16 : (q11EdgeS003G032082Y ^ 2) = N3.frac (13387497387612786823225000000000000) (67710011076910398903894773578535761) := hBridge15.trans hBridge14
  have hInt17 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67710011076910398903894773578535761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1578081992633174470741210818911414717355409 : Int) * 67710011076910398903894773578535761 + (13387497387612786823225000000000000 : Int) * 423187569230689993149342334865848506250000) * (423187569230689993149342334865848506250000 : Int) = (1661753851305754388386367068911414717355409 : Int) * 423187569230689993149342334865848506250000 * 67710011076910398903894773578535761 := rfl
  have hBridge21 : ((q11EdgeS003G032082P01U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = N3.frac (1661753851305754388386367068911414717355409) (423187569230689993149342334865848506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G032082P01LogArgument = N3.frac (1661753851305754388386367068911414717355409) (423187569230689993149342334865848506250000) := rfl
  have hInt23 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1661753851305754388386367068911414717355409 : Int) * 423187569230689993149342334865848506250000 = (1661753851305754388386367068911414717355409 : Int) * 423187569230689993149342334865848506250000 := rfl
  have hBridge26 : ((q11EdgeS003G032082P01U ^ 2) + (q11EdgeS003G032082Y ^ 2)) = q11EdgeS003G032082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G032082P01AtanArgument_exact : q11EdgeS003G032082P01U / q11EdgeS003G032082Y = q11EdgeS003G032082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G032082P01U = N3.frac (1256217334951709090903) (650528684402686422500) := rfl
  have hBridge2 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
  have hInt3 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (115704353365000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1256217334951709090903 : Int) * 260211473761074569 * (289260883412500000000 : Int) = (1256217334951709090903 : Int) * 650528684402686422500 * (115704353365000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G032082P01U / q11EdgeS003G032082Y) = N3.frac (1256217334951709090903) (289260883412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G032082P01AtanArgument = N3.frac (1256217334951709090903) (289260883412500000000) := rfl
  have hInt10 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1256217334951709090903 : Int) * 289260883412500000000 = (1256217334951709090903 : Int) * 289260883412500000000 := rfl
  have hBridge13 : (q11EdgeS003G032082P01U / q11EdgeS003G032082Y) = q11EdgeS003G032082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G032082P01LogK : Int := 2
def q11EdgeS003G032082P01LogDown : Rat := ((1079378161635 : Rat) / 1099511627776)
def q11EdgeS003G032082P01LogUp : Rat := ((269844540409 : Rat) / 274877906944)
def q11EdgeS003G032082P01LogY : Rat := ((-20133466141 : Rat) / 2178889789411)
theorem q11EdgeS003G032082P01LogK_exact : logRed q11EdgeS003G032082P01LogArgument = q11EdgeS003G032082P01LogK := by
  have hBridge1 : q11EdgeS003G032082P01LogArgument = N3.frac (1661753851305754388386367068911414717355409) (423187569230689993149342334865848506250000) := rfl
  have hInt2 : (423187569230689993149342334865848506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (122793914951915866335694466662724438495489 : Int) * 1661753851305754388386367068911414717355409 + (-482181604386926067911681210911691809284537 : Int) * 423187569230689993149342334865848506250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G032082P01LogArgument.num = (1661753851305754388386367068911414717355409 : Int) ∧ q11EdgeS003G032082P01LogArgument.den = (423187569230689993149342334865848506250000 : Nat) := N3.canonical hInt2 (122793914951915866335694466662724438495489) (-482181604386926067911681210911691809284537) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1661753851305754388386367068911414717355409 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1661753851305754388386367068911414717355409 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1661753851305754388386367068911414717355409 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 423187569230689993149342334865848506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (423187569230689993149342334865848506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 423187569230689993149342334865848506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1661753851305754388386367068911414717355409 : Int) * 1 * (1692750276922759972597369339463394025000000 : Int) = (1661753851305754388386367068911414717355409 : Int) * 423187569230689993149342334865848506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G032082P01LogArgument / pow2z (2 : Int)) = N3.frac (1661753851305754388386367068911414717355409) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1661753851305754388386367068911414717355409 : Int) * 3 ≤ (4 : Int) * 1692750276922759972597369339463394025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1785739553773776725230376151119331947933773 rfl
  have hBridge42 : (q11EdgeS003G032082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1692750276922759972597369339463394025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1692750276922759972597369339463394024999999 rfl
  have hInt45 : (2 : Int) * 1692750276922759972597369339463394025000000 ≤ (1661753851305754388386367068911414717355409 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1599761000071743219964362527807456102066227 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G032082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 138 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G032082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G032082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1661753851305754388386367068911414717355409 : Int) - (Nat.log2 423187569230689993149342334865848506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G032082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G032082P01LogDown_exact : rdn (q11EdgeS003G032082P01LogArgument / pow2z q11EdgeS003G032082P01LogK) = q11EdgeS003G032082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogArgument = N3.frac (1661753851305754388386367068911414717355409) (423187569230689993149342334865848506250000) := rfl
  have hInt10 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1661753851305754388386367068911414717355409 : Int) * 1 * (1692750276922759972597369339463394025000000 : Int) = (1661753851305754388386367068911414717355409 : Int) * 423187569230689993149342334865848506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P01LogArgument / pow2z q11EdgeS003G032082P01LogK) = N3.frac (1661753851305754388386367068911414717355409) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1692750276922759972597369339463394025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1079378161635 : Int) * 1692750276922759972597369339463394025000000 ≤ (1661753851305754388386367068911414717355409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 201246537838272278719060144305476633240384 rfl
  have hInt18 : (1661753851305754388386367068911414717355409 : Int) * 1099511627776 < ((1079378161635 : Int)+1) * 1692750276922759972597369339463394025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1491503739084487693878309195157917391759615 rfl
  have hBridge19 : (rdn (q11EdgeS003G032082P01LogArgument / pow2z q11EdgeS003G032082P01LogK)) = N3.frac (1079378161635) 1099511627776 := root129_rdn_cert (1079378161635 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P01LogDown = N3.frac (1079378161635) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079378161635 : Int) * 1099511627776 = (1079378161635 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G032082P01LogArgument / pow2z q11EdgeS003G032082P01LogK)) = q11EdgeS003G032082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P01LogUp_exact : rup (q11EdgeS003G032082P01LogArgument / pow2z q11EdgeS003G032082P01LogK) = q11EdgeS003G032082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G032082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G032082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G032082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogArgument = N3.frac (1661753851305754388386367068911414717355409) (423187569230689993149342334865848506250000) := rfl
  have hInt10 : (423187569230689993149342334865848506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1692750276922759972597369339463394025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1661753851305754388386367068911414717355409 : Int) * 1 * (1692750276922759972597369339463394025000000 : Int) = (1661753851305754388386367068911414717355409 : Int) * 423187569230689993149342334865848506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P01LogArgument / pow2z q11EdgeS003G032082P01LogK) = N3.frac (1661753851305754388386367068911414717355409) (1692750276922759972597369339463394025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1692750276922759972597369339463394025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1079378161636 : Int)-1) * 1692750276922759972597369339463394025000000 < (1661753851305754388386367068911414717355409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 201246537838272278719060144305476633240383 rfl
  have hInt18 : (1661753851305754388386367068911414717355409 : Int) * 1099511627776 ≤ (1079378161636 : Int) * 1692750276922759972597369339463394025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1491503739084487693878309195157917391759616 rfl
  have hBridge19 : (rup (q11EdgeS003G032082P01LogArgument / pow2z q11EdgeS003G032082P01LogK)) = N3.frac (1079378161636) 1099511627776 := root129_rup_cert (1079378161636 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G032082P01LogUp = N3.frac (269844540409) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1079378161636 : Int) * 274877906944 = (269844540409 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G032082P01LogArgument / pow2z q11EdgeS003G032082P01LogK)) = q11EdgeS003G032082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G032082P01LogY_exact : logCoordinate q11EdgeS003G032082P01LogDown = q11EdgeS003G032082P01LogY := by
  have hBridge1 : q11EdgeS003G032082P01LogDown = N3.frac (1079378161635) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1079378161635 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-20133466141 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G032082P01LogDown - (1 : Rat)) = N3.frac (-20133466141) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1079378161635 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2178889789411 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G032082P01LogDown + (1 : Rat)) = N3.frac (2178889789411) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-20133466141 : Int) * 1099511627776 * (2178889789411 : Int) = (-20133466141 : Int) * 1099511627776 * (2178889789411 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G032082P01LogDown - (1 : Rat)) / (q11EdgeS003G032082P01LogDown + (1 : Rat))) = N3.frac (-20133466141) (2178889789411) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G032082P01LogDown = ((q11EdgeS003G032082P01LogDown - (1 : Rat)) / (q11EdgeS003G032082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G032082P01LogDown = N3.frac (-20133466141) (2178889789411) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt23 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-20133466141 : Int) * 2178889789411 = (-20133466141 : Int) * 2178889789411 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G032082P01LogDown = q11EdgeS003G032082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G032082P01LogH0 : Rat := ((8357343195923670096435797078235568943129197658830778447711547230594318263666464617048594200013450801870246019845557720525032268 : Rat) / 8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465)
def q11EdgeS003G032082P01LogH1 : Rat := ((586794917204590597185074351085291583667838860655846950642783761627332340507715200168642193020499047363 : Rat) / 1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665)
def q11EdgeS003G032082P01LogH2 : Rat := ((74160270337044560289068151345877132043113863661641905476172194231223402063968 : Rat) / 370778737434789451676789608091460960667950478887237831719506318146660878384865)
def q11EdgeS003G032082P01LogH3 : Rat := ((2231542134294575248194053581787922842091317178734879 : Rat) / 15619757586678355614869731697071773104111850061187013)
def q11EdgeS003G032082P01LogH4 : Rat := ((52226816066524288345883060 : Rat) / 470008510725551680844965179)
def q11EdgeS003G032082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P01LogP1 : Rat := ((405356458850793431881 : Rat) / 4747560714399511927726921)
def q11EdgeS003G032082P01LogP2 : Rat := ((164313858732054988797742338727849787198161 : Rat) / 22539332736909604061861084699959268548501948140241)
def q11EdgeS003G032082P01LogP3 : Rat := ((66605683915735333096537395966195630245742783195916936601970841 : Rat) / 107006850630530866284787765682961316210086718293575131809381332798459127961)
def q11EdgeS003G032082P01LogP4 : Rat := ((26999044171417723490912157356294282203426550295560035388428163605244252322681781921 : Rat) / 508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081)
def q11EdgeS003G032082P01LogP5 : Rat := ((10944236937682042680806742313147560311900534323397846375080271971456926534320859343489334476044010823401 : Rat) / 2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601)
def q11EdgeS003G032082P01LogP6 : Rat := ((4436317129882844454825956668166107621699805066564263893951966546405416986973211180696377436438861551881667822495245414247281 : Rat) / 11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521)
theorem q11EdgeS003G032082P01LogH6_exact : hsum (q11EdgeS003G032082P01LogY ^ 2) 6 0 = q11EdgeS003G032082P01LogH6 := by
  have hBridge1 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt2 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge6 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge8 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G032082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G032082P01LogH5_exact : hsum (q11EdgeS003G032082P01LogY ^ 2) 5 1 = q11EdgeS003G032082P01LogH5 := by
  have hBridge1 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt2 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge6 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge8 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (405356458850793431881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4747560714399511927726921 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH6)) = q11EdgeS003G032082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 5 0 q11EdgeS003G032082P01LogH6 q11EdgeS003G032082P01LogH5 q11EdgeS003G032082P01LogH6_exact hBridge32
theorem q11EdgeS003G032082P01LogH4_exact : hsum (q11EdgeS003G032082P01LogY ^ 2) 4 2 = q11EdgeS003G032082P01LogH4 := by
  have hBridge1 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt2 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge6 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge8 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogH4 = N3.frac (52226816066524288345883060) (470008510725551680844965179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52223167858394631204996131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (405356458850793431881 : Int) * (1 : Int) * (52223167858394631204996131 : Int) = (405356458850793431881 : Int) * 4747560714399511927726921 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH5) = N3.frac (405356458850793431881) (52223167858394631204996131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52223167858394631204996131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (470008510725551680844965179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52223167858394631204996131 + (405356458850793431881 : Int) * 9) * (470008510725551680844965179 : Int) = (52226816066524288345883060 : Int) * 9 * 52223167858394631204996131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH5)) = N3.frac (52226816066524288345883060) (470008510725551680844965179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470008510725551680844965179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (470008510725551680844965179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52226816066524288345883060 : Int) * 470008510725551680844965179 = (52226816066524288345883060 : Int) * 470008510725551680844965179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH5)) = q11EdgeS003G032082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 4 1 q11EdgeS003G032082P01LogH5 q11EdgeS003G032082P01LogH4 q11EdgeS003G032082P01LogH5_exact hBridge32
theorem q11EdgeS003G032082P01LogH3_exact : hsum (q11EdgeS003G032082P01LogY ^ 2) 3 3 = q11EdgeS003G032082P01LogH3 := by
  have hBridge1 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt2 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge6 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge8 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogH3 = N3.frac (2231542134294575248194053581787922842091317178734879) (15619757586678355614869731697071773104111850061187013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P01LogH4 = N3.frac (52226816066524288345883060) (470008510725551680844965179) := rfl
  have hInt19 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (470008510725551680844965179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2231393940954050802124247385295967586301692865883859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (405356458850793431881 : Int) * (52226816066524288345883060 : Int) * (2231393940954050802124247385295967586301692865883859 : Int) = (21170477217778009972313784565036541374901835860 : Int) * 4747560714399511927726921 * 470008510725551680844965179 := rfl
  have hBridge23 : ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH4) = N3.frac (21170477217778009972313784565036541374901835860) (2231393940954050802124247385295967586301692865883859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2231393940954050802124247385295967586301692865883859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (15619757586678355614869731697071773104111850061187013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2231393940954050802124247385295967586301692865883859 + (21170477217778009972313784565036541374901835860 : Int) * 7) * (15619757586678355614869731697071773104111850061187013 : Int) = (2231542134294575248194053581787922842091317178734879 : Int) * 7 * 2231393940954050802124247385295967586301692865883859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH4)) = N3.frac (2231542134294575248194053581787922842091317178734879) (15619757586678355614869731697071773104111850061187013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15619757586678355614869731697071773104111850061187013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (15619757586678355614869731697071773104111850061187013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2231542134294575248194053581787922842091317178734879 : Int) * 15619757586678355614869731697071773104111850061187013 = (2231542134294575248194053581787922842091317178734879 : Int) * 15619757586678355614869731697071773104111850061187013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH4)) = q11EdgeS003G032082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 3 2 q11EdgeS003G032082P01LogH4 q11EdgeS003G032082P01LogH3 q11EdgeS003G032082P01LogH4_exact hBridge32
theorem q11EdgeS003G032082P01LogH2_exact : hsum (q11EdgeS003G032082P01LogY ^ 2) 2 4 = q11EdgeS003G032082P01LogH2 := by
  have hBridge1 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt2 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge6 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge8 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogH2 = N3.frac (74160270337044560289068151345877132043113863661641905476172194231223402063968) (370778737434789451676789608091460960667950478887237831719506318146660878384865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P01LogH3 = N3.frac (2231542134294575248194053581787922842091317178734879) (15619757586678355614869731697071773104111850061187013) := rfl
  have hInt19 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (15619757586678355614869731697071773104111850061187013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74155747486957890335357921618292192133590095777447566343901263629332175676973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (405356458850793431881 : Int) * (2231542134294575248194053581787922842091317178734879 : Int) * (74155747486957890335357921618292192133590095777447566343901263629332175676973 : Int) = (904570017333990742045945516987981904753576838867826454186120378245277399 : Int) * 4747560714399511927726921 * 15619757586678355614869731697071773104111850061187013 := rfl
  have hBridge23 : ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH3) = N3.frac (904570017333990742045945516987981904753576838867826454186120378245277399) (74155747486957890335357921618292192133590095777447566343901263629332175676973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74155747486957890335357921618292192133590095777447566343901263629332175676973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (370778737434789451676789608091460960667950478887237831719506318146660878384865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74155747486957890335357921618292192133590095777447566343901263629332175676973 + (904570017333990742045945516987981904753576838867826454186120378245277399 : Int) * 5) * (370778737434789451676789608091460960667950478887237831719506318146660878384865 : Int) = (74160270337044560289068151345877132043113863661641905476172194231223402063968 : Int) * 5 * 74155747486957890335357921618292192133590095777447566343901263629332175676973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH3)) = N3.frac (74160270337044560289068151345877132043113863661641905476172194231223402063968) (370778737434789451676789608091460960667950478887237831719506318146660878384865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (370778737434789451676789608091460960667950478887237831719506318146660878384865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (370778737434789451676789608091460960667950478887237831719506318146660878384865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74160270337044560289068151345877132043113863661641905476172194231223402063968 : Int) * 370778737434789451676789608091460960667950478887237831719506318146660878384865 = (74160270337044560289068151345877132043113863661641905476172194231223402063968 : Int) * 370778737434789451676789608091460960667950478887237831719506318146660878384865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH3)) = q11EdgeS003G032082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 2 3 q11EdgeS003G032082P01LogH3 q11EdgeS003G032082P01LogH2 q11EdgeS003G032082P01LogH3_exact hBridge32
theorem q11EdgeS003G032082P01LogH1_exact : hsum (q11EdgeS003G032082P01LogY ^ 2) 1 5 = q11EdgeS003G032082P01LogH1 := by
  have hBridge1 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt2 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge6 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge8 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogH1 = N3.frac (586794917204590597185074351085291583667838860655846950642783761627332340507715200168642193020499047363) (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P01LogH2 = N3.frac (74160270337044560289068151345877132043113863661641905476172194231223402063968) (370778737434789451676789608091460960667950478887237831719506318146660878384865) := rfl
  have hInt19 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (370778737434789451676789608091460960667950478887237831719506318146660878384865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (405356458850793431881 : Int) * (74160270337044560289068151345877132043113863661641905476172194231223402063968 : Int) * (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 : Int) = (30061344571241920056220987965331589039250053275696710586529817791013499868648626592547633412563808 : Int) * 4747560714399511927726921 * 370778737434789451676789608091460960667950478887237831719506318146660878384865 := rfl
  have hBridge23 : ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH2) = N3.frac (30061344571241920056220987965331589039250053275696710586529817791013499868648626592547633412563808) (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 + (30061344571241920056220987965331589039250053275696710586529817791013499868648626592547633412563808 : Int) * 3) * (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 : Int) = (586794917204590597185074351085291583667838860655846950642783761627332340507715200168642193020499047363 : Int) * 3 * 1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH2)) = N3.frac (586794917204590597185074351085291583667838860655846950642783761627332340507715200168642193020499047363) (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (586794917204590597185074351085291583667838860655846950642783761627332340507715200168642193020499047363 : Int) * 1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 = (586794917204590597185074351085291583667838860655846950642783761627332340507715200168642193020499047363 : Int) * 1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH2)) = q11EdgeS003G032082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 1 4 q11EdgeS003G032082P01LogH2 q11EdgeS003G032082P01LogH1 q11EdgeS003G032082P01LogH2_exact hBridge32
theorem q11EdgeS003G032082P01LogH0_exact : hsum (q11EdgeS003G032082P01LogY ^ 2) 0 6 = q11EdgeS003G032082P01LogH0 := by
  have hBridge1 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt2 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge6 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge8 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G032082P01LogH0 = N3.frac (8357343195923670096435797078235568943129197658830778447711547230594318263666464617048594200013450801870246019845557720525032268) (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G032082P01LogH1 = N3.frac (586794917204590597185074351085291583667838860655846950642783761627332340507715200168642193020499047363) (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665) := rfl
  have hInt19 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (405356458850793431881 : Int) * (586794917204590597185074351085291583667838860655846950642783761627332340507715200168642193020499047363 : Int) * (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 : Int) = (237861109709697367233867394609254917522810112480535750726544622459234568999354074564620891141769776591288330143257933179803 : Int) * 4747560714399511927726921 * 1760294567580058065795054390291978756236398831807713761796591695428623981023539654626148936161259450665 := rfl
  have hBridge23 : ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH1) = N3.frac (237861109709697367233867394609254917522810112480535750726544622459234568999354074564620891141769776591288330143257933179803) (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 + (237861109709697367233867394609254917522810112480535750726544622459234568999354074564620891141769776591288330143257933179803 : Int) * 1) * (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 : Int) = (8357343195923670096435797078235568943129197658830778447711547230594318263666464617048594200013450801870246019845557720525032268 : Int) * 1 * 8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH1)) = N3.frac (8357343195923670096435797078235568943129197658830778447711547230594318263666464617048594200013450801870246019845557720525032268) (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8357343195923670096435797078235568943129197658830778447711547230594318263666464617048594200013450801870246019845557720525032268 : Int) * 8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 = (8357343195923670096435797078235568943129197658830778447711547230594318263666464617048594200013450801870246019845557720525032268 : Int) * 8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G032082P01LogY ^ 2) * q11EdgeS003G032082P01LogH1)) = q11EdgeS003G032082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 0 5 q11EdgeS003G032082P01LogH1 q11EdgeS003G032082P01LogH0 q11EdgeS003G032082P01LogH1_exact hBridge32
theorem q11EdgeS003G032082P01LogP0_exact : (q11EdgeS003G032082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P01LogP0 := by
  have hBridge1 : q11EdgeS003G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G032082P01LogP1_exact : (q11EdgeS003G032082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P01LogP1 := by
  have hBridge1 : q11EdgeS003G032082P01LogP1 = N3.frac (405356458850793431881) (4747560714399511927726921) := rfl
  have hBridge2 : q11EdgeS003G032082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt4 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge8 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge10 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (405356458850793431881 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 1 * 4747560714399511927726921 := rfl
  have hBridge15 : (q11EdgeS003G032082P01LogP0 * (q11EdgeS003G032082P01LogY ^ 2)) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (405356458850793431881 : Int) * 4747560714399511927726921 = (405356458850793431881 : Int) * 4747560714399511927726921 := rfl
  have hBridge19 : (q11EdgeS003G032082P01LogP0 * (q11EdgeS003G032082P01LogY ^ 2)) = q11EdgeS003G032082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 0 q11EdgeS003G032082P01LogP0 q11EdgeS003G032082P01LogP1 q11EdgeS003G032082P01LogP0_exact hBridge19
theorem q11EdgeS003G032082P01LogP2_exact : (q11EdgeS003G032082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P01LogP2 := by
  have hBridge1 : q11EdgeS003G032082P01LogP2 = N3.frac (164313858732054988797742338727849787198161) (22539332736909604061861084699959268548501948140241) := rfl
  have hBridge2 : q11EdgeS003G032082P01LogP1 = N3.frac (405356458850793431881) (4747560714399511927726921) := rfl
  have hBridge3 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt4 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge8 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge10 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge9.trans hBridge8
  have hInt11 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22539332736909604061861084699959268548501948140241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (405356458850793431881 : Int) * (405356458850793431881 : Int) * (22539332736909604061861084699959268548501948140241 : Int) = (164313858732054988797742338727849787198161 : Int) * 4747560714399511927726921 * 4747560714399511927726921 := rfl
  have hBridge15 : (q11EdgeS003G032082P01LogP1 * (q11EdgeS003G032082P01LogY ^ 2)) = N3.frac (164313858732054988797742338727849787198161) (22539332736909604061861084699959268548501948140241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22539332736909604061861084699959268548501948140241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22539332736909604061861084699959268548501948140241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (164313858732054988797742338727849787198161 : Int) * 22539332736909604061861084699959268548501948140241 = (164313858732054988797742338727849787198161 : Int) * 22539332736909604061861084699959268548501948140241 := rfl
  have hBridge19 : (q11EdgeS003G032082P01LogP1 * (q11EdgeS003G032082P01LogY ^ 2)) = q11EdgeS003G032082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 1 q11EdgeS003G032082P01LogP1 q11EdgeS003G032082P01LogP2 q11EdgeS003G032082P01LogP1_exact hBridge19
theorem q11EdgeS003G032082P01LogP3_exact : (q11EdgeS003G032082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P01LogP3 := by
  have hBridge1 : q11EdgeS003G032082P01LogP3 = N3.frac (66605683915735333096537395966195630245742783195916936601970841) (107006850630530866284787765682961316210086718293575131809381332798459127961) := rfl
  have hBridge2 : q11EdgeS003G032082P01LogP2 = N3.frac (164313858732054988797742338727849787198161) (22539332736909604061861084699959268548501948140241) := rfl
  have hBridge3 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt4 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge8 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge10 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge9.trans hBridge8
  have hInt11 : (22539332736909604061861084699959268548501948140241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107006850630530866284787765682961316210086718293575131809381332798459127961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (164313858732054988797742338727849787198161 : Int) * (405356458850793431881 : Int) * (107006850630530866284787765682961316210086718293575131809381332798459127961 : Int) = (66605683915735333096537395966195630245742783195916936601970841 : Int) * 22539332736909604061861084699959268548501948140241 * 4747560714399511927726921 := rfl
  have hBridge15 : (q11EdgeS003G032082P01LogP2 * (q11EdgeS003G032082P01LogY ^ 2)) = N3.frac (66605683915735333096537395966195630245742783195916936601970841) (107006850630530866284787765682961316210086718293575131809381332798459127961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107006850630530866284787765682961316210086718293575131809381332798459127961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107006850630530866284787765682961316210086718293575131809381332798459127961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66605683915735333096537395966195630245742783195916936601970841 : Int) * 107006850630530866284787765682961316210086718293575131809381332798459127961 = (66605683915735333096537395966195630245742783195916936601970841 : Int) * 107006850630530866284787765682961316210086718293575131809381332798459127961 := rfl
  have hBridge19 : (q11EdgeS003G032082P01LogP2 * (q11EdgeS003G032082P01LogY ^ 2)) = q11EdgeS003G032082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 2 q11EdgeS003G032082P01LogP2 q11EdgeS003G032082P01LogP3 q11EdgeS003G032082P01LogP2_exact hBridge19
theorem q11EdgeS003G032082P01LogP4_exact : (q11EdgeS003G032082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P01LogP4 := by
  have hBridge1 : q11EdgeS003G032082P01LogP4 = N3.frac (26999044171417723490912157356294282203426550295560035388428163605244252322681781921) (508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081) := rfl
  have hBridge2 : q11EdgeS003G032082P01LogP3 = N3.frac (66605683915735333096537395966195630245742783195916936601970841) (107006850630530866284787765682961316210086718293575131809381332798459127961) := rfl
  have hBridge3 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt4 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge8 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge10 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge9.trans hBridge8
  have hInt11 : (107006850630530866284787765682961316210086718293575131809381332798459127961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66605683915735333096537395966195630245742783195916936601970841 : Int) * (405356458850793431881 : Int) * (508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081 : Int) = (26999044171417723490912157356294282203426550295560035388428163605244252322681781921 : Int) * 107006850630530866284787765682961316210086718293575131809381332798459127961 * 4747560714399511927726921 := rfl
  have hBridge15 : (q11EdgeS003G032082P01LogP3 * (q11EdgeS003G032082P01LogY ^ 2)) = N3.frac (26999044171417723490912157356294282203426550295560035388428163605244252322681781921) (508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26999044171417723490912157356294282203426550295560035388428163605244252322681781921 : Int) * 508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081 = (26999044171417723490912157356294282203426550295560035388428163605244252322681781921 : Int) * 508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081 := rfl
  have hBridge19 : (q11EdgeS003G032082P01LogP3 * (q11EdgeS003G032082P01LogY ^ 2)) = q11EdgeS003G032082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 3 q11EdgeS003G032082P01LogP3 q11EdgeS003G032082P01LogP4 q11EdgeS003G032082P01LogP3_exact hBridge19
theorem q11EdgeS003G032082P01LogP5_exact : (q11EdgeS003G032082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P01LogP5 := by
  have hBridge1 : q11EdgeS003G032082P01LogP5 = N3.frac (10944236937682042680806742313147560311900534323397846375080271971456926534320859343489334476044010823401) (2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601) := rfl
  have hBridge2 : q11EdgeS003G032082P01LogP4 = N3.frac (26999044171417723490912157356294282203426550295560035388428163605244252322681781921) (508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081) := rfl
  have hBridge3 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt4 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge8 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge10 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge9.trans hBridge8
  have hInt11 : (508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26999044171417723490912157356294282203426550295560035388428163605244252322681781921 : Int) * (405356458850793431881 : Int) * (2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601 : Int) = (10944236937682042680806742313147560311900534323397846375080271971456926534320859343489334476044010823401 : Int) * 508021520225124982913435610473875542925367628227334418988915352216053096976490520815627398603538081 * 4747560714399511927726921 := rfl
  have hBridge15 : (q11EdgeS003G032082P01LogP4 * (q11EdgeS003G032082P01LogY ^ 2)) = N3.frac (10944236937682042680806742313147560311900534323397846375080271971456926534320859343489334476044010823401) (2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10944236937682042680806742313147560311900534323397846375080271971456926534320859343489334476044010823401 : Int) * 2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601 = (10944236937682042680806742313147560311900534323397846375080271971456926534320859343489334476044010823401 : Int) * 2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601 := rfl
  have hBridge19 : (q11EdgeS003G032082P01LogP4 * (q11EdgeS003G032082P01LogY ^ 2)) = q11EdgeS003G032082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 4 q11EdgeS003G032082P01LogP4 q11EdgeS003G032082P01LogP5 q11EdgeS003G032082P01LogP4_exact hBridge19
theorem q11EdgeS003G032082P01LogP6_exact : (q11EdgeS003G032082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P01LogP6 := by
  have hBridge1 : q11EdgeS003G032082P01LogP6 = N3.frac (4436317129882844454825956668166107621699805066564263893951966546405416986973211180696377436438861551881667822495245414247281) (11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521) := rfl
  have hBridge2 : q11EdgeS003G032082P01LogP5 = N3.frac (10944236937682042680806742313147560311900534323397846375080271971456926534320859343489334476044010823401) (2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601) := rfl
  have hBridge3 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hInt4 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge8 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge10 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge9.trans hBridge8
  have hInt11 : (2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10944236937682042680806742313147560311900534323397846375080271971456926534320859343489334476044010823401 : Int) * (405356458850793431881 : Int) * (11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521 : Int) = (4436317129882844454825956668166107621699805066564263893951966546405416986973211180696377436438861551881667822495245414247281 : Int) * 2411863011490320461491648834297535263553152914493015270407163257134735650533179008073313009847708234370463125978474592378601 * 4747560714399511927726921 := rfl
  have hBridge15 : (q11EdgeS003G032082P01LogP5 * (q11EdgeS003G032082P01LogY ^ 2)) = N3.frac (4436317129882844454825956668166107621699805066564263893951966546405416986973211180696377436438861551881667822495245414247281) (11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4436317129882844454825956668166107621699805066564263893951966546405416986973211180696377436438861551881667822495245414247281 : Int) * 11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521 = (4436317129882844454825956668166107621699805066564263893951966546405416986973211180696377436438861551881667822495245414247281 : Int) * 11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521 := rfl
  have hBridge19 : (q11EdgeS003G032082P01LogP5 * (q11EdgeS003G032082P01LogY ^ 2)) = q11EdgeS003G032082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01LogY ^ 2) 5 q11EdgeS003G032082P01LogP5 q11EdgeS003G032082P01LogP6 q11EdgeS003G032082P01LogP5_exact hBridge19
def q11EdgeS003G032082P01LogPositive : QI := ⟨((375981671755 : Rat) / 274877906944), ((751963343511 : Rat) / 549755813888)⟩
theorem q11EdgeS003G032082P01LogPositive_exact : logPos q11EdgeS003G032082P01LogArgument q11EdgeS003G032082P01LogK = q11EdgeS003G032082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G032082P01LogArgument q11EdgeS003G032082P01LogK q11EdgeS003G032082P01LogDown q11EdgeS003G032082P01LogUp q11EdgeS003G032082P01LogY q11EdgeS003G032082P01LogH0 q11EdgeS003G032082P01LogP6 q11EdgeS003G032082P01LogPositive
    q11EdgeS003G032082P01LogDown_exact q11EdgeS003G032082P01LogUp_exact q11EdgeS003G032082P01LogY_exact q11EdgeS003G032082P01LogH0_exact q11EdgeS003G032082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P01LogDown = N3.frac (1079378161635) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G032082P01LogUp = N3.frac (269844540409) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G032082P01LogY = N3.frac (-20133466141) (2178889789411) := rfl
  have hBridge7 : q11EdgeS003G032082P01LogH0 = N3.frac (8357343195923670096435797078235568943129197658830778447711547230594318263666464617048594200013450801870246019845557720525032268) (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465) := rfl
  have hBridge8 : q11EdgeS003G032082P01LogP6 = N3.frac (4436317129882844454825956668166107621699805066564263893951966546405416986973211180696377436438861551881667822495245414247281) (11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1079378161635 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1079378161634 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G032082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2178889789411 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2178889789410 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-20133466141 : Int) * 1 < (0 : Int) * 2178889789411 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20133466140 rfl
  have hBridge16 : q11EdgeS003G032082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G032082P01LogY) = N3.frac (20133466141) (2178889789411) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-20133466141) (2178889789411))
  have hInt18 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-20133466141 : Int) * (8357343195923670096435797078235568943129197658830778447711547230594318263666464617048594200013450801870246019845557720525032268 : Int) * (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 : Int) = (-168262286263845941107044325255002555338362855652565947525672975101893026068506675884522402677619793464023897715900550415451877910710437788 : Int) * 2178889789411 * 8357105334813960399068563210840959688211674848718297911960820685971859029097465262974029579122309032093654731515414462591852465 := rfl
  have hBridge22 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0) = N3.frac (-168262286263845941107044325255002555338362855652565947525672975101893026068506675884522402677619793464023897715900550415451877910710437788) (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-168262286263845941107044325255002555338362855652565947525672975101893026068506675884522402677619793464023897715900550415451877910710437788 : Int) * (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 : Int) = (-336524572527691882214088650510005110676725711305131895051345950203786052137013351769044805355239586928047795431801100830903755821420875576 : Int) * 1 * 18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) = N3.frac (-336524572527691882214088650510005110676725711305131895051345950203786052137013351769044805355239586928047795431801100830903755821420875576) (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24949303629772070461016388054484172445219009262362498588432182498946025918477936921750173387911115719982408764927037380919037118747085863723891254202511092270131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20133466141 : Int) * (4436317129882844454825956668166107621699805066564263893951966546405416986973211180696377436438861551881667822495245414247281 : Int) * (24949303629772070461016388054484172445219009262362498588432182498946025918477936921750173387911115719982408764927037380919037118747085863723891254202511092270131 : Int) = (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621 : Int) * 2178889789411 * 11450466081864744055381856786388487364660067694450612144299227292234120200087694072678097774150621591997603918559656057202725492802227128240572017521 := rfl
  have hBridge32 : ((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) = N3.frac (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621) (24949303629772070461016388054484172445219009262362498588432182498946025918477936921750173387911115719982408764927037380919037118747085863723891254202511092270131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2178889789411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-20133466141 : Int) * (-20133466141 : Int) * (4747560714399511927726921 : Int) = (405356458850793431881 : Int) * 2178889789411 * 2178889789411 := rfl
  have hBridge37 : (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) = N3.frac (405356458850793431881) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G032082P01LogY ^ 2) = (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogY) := pow_two q11EdgeS003G032082P01LogY
  have hBridge39 : (q11EdgeS003G032082P01LogY ^ 2) = N3.frac (405356458850793431881) (4747560714399511927726921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4747560714399511927726921 - (405356458850793431881 : Int) * 1) * (4747560714399511927726921 : Int) = (4747155357940661134295040 : Int) * 1 * 4747560714399511927726921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2)) = N3.frac (4747155357940661134295040) (4747560714399511927726921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24949303629772070461016388054484172445219009262362498588432182498946025918477936921750173387911115719982408764927037380919037118747085863723891254202511092270131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4747560714399511927726921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24947173407121208200947166880348465932555382982087796787205575394511019990821077959474098106147660790246124169239592854087255015667440532021228962045081619005440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4747155357940661134295040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621 : Int) * 4747560714399511927726921 * (24947173407121208200947166880348465932555382982087796787205575394511019990821077959474098106147660790246124169239592854087255015667440532021228962045081619005440 : Int) = (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621 : Int) * 24949303629772070461016388054484172445219009262362498588432182498946025918477936921750173387911115719982408764927037380919037118747085863723891254202511092270131 * (4747155357940661134295040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))) = N3.frac (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621) (24947173407121208200947166880348465932555382982087796787205575394511019990821077959474098106147660790246124169239592854087255015667440532021228962045081619005440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24947173407121208200947166880348465932555382982087796787205575394511019990821077959474098106147660790246124169239592854087255015667440532021228962045081619005440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621 : Int) * (12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720 : Int) = (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621 : Int) * 1 * 24947173407121208200947166880348465932555382982087796787205575394511019990821077959474098106147660790246124169239592854087255015667440532021228962045081619005440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2)))) = N3.frac (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621) (12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G032082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G032082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G032082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G032082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((269844540409 : Int) * 1099511627776 - (1079378161635 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G032082P01LogUp - q11EdgeS003G032082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079378161635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1079378161635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1079378161635 : Int) = (1 : Int) * 1099511627776 * (1079378161635 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G032082P01LogUp - q11EdgeS003G032082P01LogDown) / q11EdgeS003G032082P01LogDown) = N3.frac (1) (1079378161635) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-336524572527691882214088650510005110676725711305131895051345950203786052137013351769044805355239586928047795431801100830903755821420875576 : Int) * 12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720 - (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621 : Int) * 18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115) * (2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320 : Int) = (-53251147585117437853669222644097834760517689464622892045949313035659108292334411450261276371458943231901929173335623279558932436983377818352393933529387032180219 : Int) * 18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 * 12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) = N3.frac (-53251147585117437853669222644097834760517689464622892045949313035659108292334411450261276371458943231901929173335623279558932436983377818352393933529387032180219) (2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G032082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-53251147585117437853669222644097834760517689464622892045949313035659108292334411450261276371458943231901929173335623279558932436983377818352393933529387032180219 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320) * (274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 : Int) = (375863588776090049625369231129503039029574982214150689672890528342294185699347645812388648810673390129946839624783302198744511383389930591691016952785487035903730202450457991413 : Int) * 2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) + ((q11EdgeS003G032082P01LogK : Rat) * L2.lo)) = N3.frac (375863588776090049625369231129503039029574982214150689672890528342294185699347645812388648810673390129946839624783302198744511383389930591691016952785487035903730202450457991413) (274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-336524572527691882214088650510005110676725711305131895051345950203786052137013351769044805355239586928047795431801100830903755821420875576 : Int) * 12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720 + (89318440725234548128008002626455500365255062173971858309470733142418168166211385380593147917898198671396273942817221681233151014812621 : Int) * 18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115) * (2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320 : Int) = (-53251147585117437853669181378978219702156454324925678623508144287820383917335872474782564574265250442241883339301285210591146251904816236795977203813618188749317 : Int) * 18209211483058334820789395215019600647260676430315417420654673602539956481782355008235371045215892889150606598380965163297145154708231248115 * 12473586703560604100473583440174232966277691491043898393602787697255509995410538979737049053073830395123062084619796427043627507833720266010614481022540809502720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) = N3.frac (-53251147585117437853669181378978219702156454324925678623508144287820383917335872474782564574265250442241883339301285210591146251904816236795977203813618188749317) (2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1079378161635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (576279705704499909441879554936049563042029346886228105784448791613204561787966900863851666252010964254685468309434594929415590861917876289690389023241385399025664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-53251147585117437853669181378978219702156454324925678623508144287820383917335872474782564574265250442241883339301285210591146251904816236795977203813618188749317 : Int) * 1079378161635 + (1 : Int) * 2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320) * (576279705704499909441879554936049563042029346886228105784448791613204561787966900863851666252010964254685468309434594929415590861917876289690389023241385399025664 : Int) = (-10650229516489587843847038922047106095680763221480734403707203747129598716898889545640120401656794656361318937516383789024798282571075414819808809030436923572737 : Int) * 2881398528522499547209397774680247815210146734431140528922243958066022808939834504319258331260054821273427341547172974647077954309589381448451945116206926995128320 * 1079378161635 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) + ((q11EdgeS003G032082P01LogUp - q11EdgeS003G032082P01LogDown) / q11EdgeS003G032082P01LogDown)) = N3.frac (-10650229516489587843847038922047106095680763221480734403707203747129598716898889545640120401656794656361318937516383789024798282571075414819808809030436923572737) (576279705704499909441879554936049563042029346886228105784448791613204561787966900863851666252010964254685468309434594929415590861917876289690389023241385399025664) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G032082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (576279705704499909441879554936049563042029346886228105784448791613204561787966900863851666252010964254685468309434594929415590861917876289690389023241385399025664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10650229516489587843847038922047106095680763221480734403707203747129598716898889545640120401656794656361318937516383789024798282571075414819808809030436923572737 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 576279705704499909441879554936049563042029346886228105784448791613204561787966900863851666252010964254685468309434594929415590861917876289690389023241385399025664) * (274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 : Int) = (375863588776344632854452943239155301085595019760936017170166222976624305382201769084158431828886150955936930104469449314164070452758516816585302707656510326272138204372341942027 : Int) * 576279705704499909441879554936049563042029346886228105784448791613204561787966900863851666252010964254685468309434594929415590861917876289690389023241385399025664 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) + ((q11EdgeS003G032082P01LogUp - q11EdgeS003G032082P01LogDown) / q11EdgeS003G032082P01LogDown)) + ((q11EdgeS003G032082P01LogK : Rat) * L2.hi)) = N3.frac (375863588776344632854452943239155301085595019760936017170166222976624305382201769084158431828886150955936930104469449314164070452758516816585302707656510326272138204372341942027) (274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1503926687020 : Int) * 274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 ≤ (375863588776090049625369231129503039029574982214150689672890528342294185699347645812388648810673390129946839624783302198744511383389930591691016952785487035903730202450457991413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137681517014646606038055104039533856305810684212934204307495825621342338672047235250183226344899340539800483068380752215698375703463463099794201386837397486637090135215060287488 rfl
  have hInt115 : (375863588776090049625369231129503039029574982214150689672890528342294185699347645812388648810673390129946839624783302198744511383389930591691016952785487035903730202450457991413 : Int) * 1099511627776 < ((1503926687020 : Int)+1) * 274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137110060183620333812694653219858673678677491601803166080749180755498520639994476968984323862243949147683050938422090367679267339061769353404417036262780945362909864784939712511 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) + ((q11EdgeS003G032082P01LogK : Rat) * L2.lo))) = N3.frac (1503926687020) 1099511627776 := root129_rdn_cert (1503926687020 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1503926687022 : Int)-1) * 274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 < (375863588776344632854452943239155301085595019760936017170166222976624305382201769084158431828886150955936930104469449314164070452758516816585302707656510326272138204372341942027 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142807160430682272839627001315253309459895700961048046752669803084335435456962477716450586217086721017553225534344251181958673314265174505723321891513003973471449071383794941951 rfl
  have hInt119 : (375863588776344632854452943239155301085595019760936017170166222976624305382201769084158431828886150955936930104469449314164070452758516816585302707656510326272138204372341942027 : Int) * 1099511627776 ≤ (1503926687022 : Int) * 274791577198266939850749757259392529984488175814737370388245006376840859312041712219167550207143289687483534006802842583377643042525232453198618423100178432000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131984416767584667011122755944139220524592474853689323635575203292505423855079234502716963990056568669930308472458591401418969728260057947475296531587174458528550928616205058048 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) + ((q11EdgeS003G032082P01LogUp - q11EdgeS003G032082P01LogDown) / q11EdgeS003G032082P01LogDown)) + ((q11EdgeS003G032082P01LogK : Rat) * L2.hi))) = N3.frac (1503926687022) 1099511627776 := root129_rup_cert (1503926687022 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G032082P01LogPositive.lo = N3.frac (375981671755) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G032082P01LogPositive.hi = N3.frac (751963343511) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1503926687020 : Int) * 274877906944 = (375981671755 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) + ((q11EdgeS003G032082P01LogK : Rat) * L2.lo))) = q11EdgeS003G032082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1503926687022 : Int) * 549755813888 = (751963343511 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G032082P01LogY * q11EdgeS003G032082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G032082P01LogY) * q11EdgeS003G032082P01LogP6) / ((1 : Rat) - (q11EdgeS003G032082P01LogY ^ 2))))) + ((q11EdgeS003G032082P01LogUp - q11EdgeS003G032082P01LogDown) / q11EdgeS003G032082P01LogDown)) + ((q11EdgeS003G032082P01LogK : Rat) * L2.hi))) = q11EdgeS003G032082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G032082P01LogValue : QI := ⟨((375981671755 : Rat) / 274877906944), ((751963343511 : Rat) / 549755813888)⟩
theorem q11EdgeS003G032082P01LogValue_exact : logI q11EdgeS003G032082P01LogArgument = q11EdgeS003G032082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G032082P01LogArgument q11EdgeS003G032082P01LogK q11EdgeS003G032082P01LogPositive q11EdgeS003G032082P01LogValue q11EdgeS003G032082P01LogK_exact q11EdgeS003G032082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P01LogArgument = N3.frac (1661753851305754388386367068911414717355409) (423187569230689993149342334865848506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (423187569230689993149342334865848506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 423187569230689993149342334865848506249999 rfl
  have hInt7 : (0 : Int) * 423187569230689993149342334865848506250000 < (1661753851305754388386367068911414717355409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1661753851305754388386367068911414717355408 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G032082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P01LogPositive.lo = N3.frac (375981671755) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G032082P01LogPositive.hi = N3.frac (751963343511) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G032082P01LogValue.lo = N3.frac (375981671755) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G032082P01LogValue.hi = N3.frac (751963343511) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (375981671755 : Int) * 274877906944 = (375981671755 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G032082P01LogPositive.lo = q11EdgeS003G032082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (751963343511 : Int) * 549755813888 = (751963343511 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G032082P01LogPositive.hi = q11EdgeS003G032082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G032082P01AtanMagnitude : Rat := ((1256217334951709090903 : Rat) / 289260883412500000000)
def q11EdgeS003G032082P01AtanReduced : Rat := ((289260883412500000000 : Rat) / 1256217334951709090903)
def q11EdgeS003G032082P01AtanRatio : Rat := ((-99173801301709090903 : Rat) / 5314130223219336363612)
def q11EdgeS003G032082P01AtanDown : Rat := ((-10259698495 : Rat) / 549755813888)
def q11EdgeS003G032082P01AtanUp : Rat := ((-20519396989 : Rat) / 1099511627776)
def q11EdgeS003G032082P01AtanIndex : Nat := 1
theorem q11EdgeS003G032082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G032082P01AtanArgument = q11EdgeS003G032082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G032082P01AtanArgument = N3.frac (1256217334951709090903) (289260883412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (289260883412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289260883412499999999 rfl
  have hInt5 : (0 : Int) * 289260883412500000000 ≤ (1256217334951709090903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1256217334951709090903 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G032082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G032082P01AtanMagnitude = N3.frac (1256217334951709090903) (289260883412500000000) := rfl
  have hInt8 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256217334951709090903 : Int) * 289260883412500000000 = (1256217334951709090903 : Int) * 289260883412500000000 := rfl
  have hBridge11 : q11EdgeS003G032082P01AtanArgument = q11EdgeS003G032082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G032082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G032082P01AtanMagnitude = q11EdgeS003G032082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G032082P01AtanMagnitude = N3.frac (1256217334951709090903) (289260883412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (289260883412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289260883412499999999 rfl
  have hInt5 : (1 : Int) * 289260883412500000000 < (1256217334951709090903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966956451539209090902 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (289260883412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 289260883412500000000 * (1256217334951709090903 : Int) = (289260883412500000000 : Int) * 1 * (1256217334951709090903 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G032082P01AtanMagnitude) = N3.frac (289260883412500000000) (1256217334951709090903) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G032082P01AtanReduced = N3.frac (289260883412500000000) (1256217334951709090903) := rfl
  have hInt14 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (289260883412500000000 : Int) * 1256217334951709090903 = (289260883412500000000 : Int) * 1256217334951709090903 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G032082P01AtanMagnitude) = q11EdgeS003G032082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G032082P01AtanIndex_exact : atIdx q11EdgeS003G032082P01AtanReduced = q11EdgeS003G032082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G032082P01AtanReduced = N3.frac (289260883412500000000) (1256217334951709090903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1256217334951709090903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256217334951709090902 rfl
  have hInt12 : (1 : Int) * 1256217334951709090903 ≤ (289260883412500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1057869732348290909097 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G032082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1256217334951709090903 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1256217334951709090902 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (289260883412500000000 : Int) * 8 < (3 : Int) * 1256217334951709090903 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1454564937555127272708 rfl
  have hBridge25 : q11EdgeS003G032082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G032082P01AtanIndex]
theorem q11EdgeS003G032082P01AtanRatio_exact : (q11EdgeS003G032082P01AtanReduced - (q11EdgeS003G032082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G032082P01AtanReduced * ((q11EdgeS003G032082P01AtanIndex : Rat) / 4)) = q11EdgeS003G032082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G032082P01AtanReduced = N3.frac (289260883412500000000) (1256217334951709090903) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G032082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G032082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G032082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G032082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5024869339806836363612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((289260883412500000000 : Int) * 4 - (1 : Int) * 1256217334951709090903) * (5024869339806836363612 : Int) = (-99173801301709090903 : Int) * 1256217334951709090903 * 4 := rfl
  have hBridge16 : (q11EdgeS003G032082P01AtanReduced - ((q11EdgeS003G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-99173801301709090903) (5024869339806836363612) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (289260883412500000000 : Int) * (1 : Int) * (1256217334951709090903 : Int) = (72315220853125000000 : Int) * 1256217334951709090903 * 4 := rfl
  have hBridge22 : (q11EdgeS003G032082P01AtanReduced * ((q11EdgeS003G032082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (72315220853125000000) (1256217334951709090903) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1256217334951709090903 + (72315220853125000000 : Int) * 1) * (1256217334951709090903 : Int) = (1328532555804834090903 : Int) * 1 * 1256217334951709090903 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G032082P01AtanReduced * ((q11EdgeS003G032082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1328532555804834090903) (1256217334951709090903) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5024869339806836363612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1256217334951709090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5314130223219336363612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1328532555804834090903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-99173801301709090903 : Int) * 1256217334951709090903 * (5314130223219336363612 : Int) = (-99173801301709090903 : Int) * 5024869339806836363612 * (1328532555804834090903 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G032082P01AtanReduced - ((q11EdgeS003G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P01AtanReduced * ((q11EdgeS003G032082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-99173801301709090903) (5314130223219336363612) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G032082P01AtanRatio = N3.frac (-99173801301709090903) (5314130223219336363612) := rfl
  have hInt35 : (5314130223219336363612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5314130223219336363612 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-99173801301709090903 : Int) * 5314130223219336363612 = (-99173801301709090903 : Int) * 5314130223219336363612 := rfl
  have hBridge38 : ((q11EdgeS003G032082P01AtanReduced - ((q11EdgeS003G032082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G032082P01AtanReduced * ((q11EdgeS003G032082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G032082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G032082P01AtanDown_exact : rdn q11EdgeS003G032082P01AtanRatio = q11EdgeS003G032082P01AtanDown := by
  have hBridge1 : q11EdgeS003G032082P01AtanRatio = N3.frac (-99173801301709090903) (5314130223219336363612) := rfl
  have hInt2 : 0 < (5314130223219336363612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-20519396990 : Int) * 5314130223219336363612 ≤ (-99173801301709090903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4819128459722934606152 rfl
  have hInt4 : (-99173801301709090903 : Int) * 1099511627776 < ((-20519396990 : Int)+1) * 5314130223219336363612 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495001763496401757459 rfl
  have hBridge5 : (rdn q11EdgeS003G032082P01AtanRatio) = N3.frac (-20519396990) 1099511627776 := root129_rdn_cert (-20519396990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20519396990 : Int) * 549755813888 = (-10259698495 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G032082P01AtanRatio) = q11EdgeS003G032082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G032082P01AtanUp_exact : rup q11EdgeS003G032082P01AtanRatio = q11EdgeS003G032082P01AtanUp := by
  have hBridge1 : q11EdgeS003G032082P01AtanRatio = N3.frac (-99173801301709090903) (5314130223219336363612) := rfl
  have hInt2 : 0 < (5314130223219336363612 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-20519396989 : Int)-1) * 5314130223219336363612 < (-99173801301709090903 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4819128459722934606151 rfl
  have hInt4 : (-99173801301709090903 : Int) * 1099511627776 ≤ (-20519396989 : Int) * 5314130223219336363612 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495001763496401757460 rfl
  have hBridge5 : (rup q11EdgeS003G032082P01AtanRatio) = N3.frac (-20519396989) 1099511627776 := root129_rup_cert (-20519396989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G032082P01AtanUp = N3.frac (-20519396989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-20519396989 : Int) * 1099511627776 = (-20519396989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G032082P01AtanRatio) = q11EdgeS003G032082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G032082P01AtanH0 : Rat := ((1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS003G032082P01AtanH1 : Rat := ((1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991 : Rat) / (693 * 2 ^ 312))
def q11EdgeS003G032082P01AtanH2 : Rat := ((19126882745613622913113133721283033412867083545688605003873455914868493637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G032082P01AtanH3 : Rat := ((9040592454148208366322691159394352789556794731839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G032082P01AtanH4 : Rat := ((3323598651221355483056759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G032082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G032082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G032082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G032082P01AtanP1 : Rat := ((105261413208305265025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G032082P01AtanP2 : Rat := ((11079965110609582107133044087135488250625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G032082P01AtanP3 : Rat := ((1166292785841480972769624039734023307211452706254214246890625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G032082P01AtanP4 : Rat := ((122765626852325609057800411572442781358417457161201178523975617674807422812890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G032082P01AtanP5 : Rat := ((12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G032082P01AtanP6 : Rat := ((1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G032082P01AtanH6_exact : hsum (-q11EdgeS003G032082P01AtanDown ^ 2) 6 0 = q11EdgeS003G032082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge8 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (-105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G032082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G032082P01AtanH5_exact : hsum (-q11EdgeS003G032082P01AtanDown ^ 2) 5 1 = q11EdgeS003G032082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge8 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (-105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-105261413208305265025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH6)) = q11EdgeS003G032082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P01AtanDown ^ 2) 5 0 q11EdgeS003G032082P01AtanH6 q11EdgeS003G032082P01AtanH5 q11EdgeS003G032082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2531edae12be4502 : q11EdgeS003G032082P01AtanH4 = N3.frac (3323598651221355483056759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanH4_exact : hsum (-q11EdgeS003G032082P01AtanDown ^ 2) 4 2 = q11EdgeS003G032082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge8 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (-105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P01AtanH4 = N3.frac (3323598651221355483056759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2531edae12be4502
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-105261413208305265025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-105261413208305265025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH5) = N3.frac (-105261413208305265025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-105261413208305265025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323598651221355483056759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH5)) = N3.frac (3323598651221355483056759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323598651221355483056759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323598651221355483056759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH5)) = q11EdgeS003G032082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P01AtanDown ^ 2) 4 1 q11EdgeS003G032082P01AtanH5 q11EdgeS003G032082P01AtanH4 q11EdgeS003G032082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a1bf08d5028cee70 : q11EdgeS003G032082P01AtanH3 = N3.frac (9040592454148208366322691159394352789556794731839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanH3_exact : hsum (-q11EdgeS003G032082P01AtanDown ^ 2) 3 3 = q11EdgeS003G032082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge8 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (-105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P01AtanH3 = N3.frac (9040592454148208366322691159394352789556794731839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1bf08d5028cee70
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P01AtanH4 = N3.frac (3323598651221355483056759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2531edae12be4502
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-105261413208305265025 : Int) * (3323598651221355483056759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-349846690964777151801249005378342080612553975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH4) = N3.frac (-349846690964777151801249005378342080612553975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-349846690964777151801249005378342080612553975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9040592454148208366322691159394352789556794731839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH4)) = N3.frac (9040592454148208366322691159394352789556794731839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9040592454148208366322691159394352789556794731839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9040592454148208366322691159394352789556794731839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH4)) = q11EdgeS003G032082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P01AtanDown ^ 2) 3 2 q11EdgeS003G032082P01AtanH4 q11EdgeS003G032082P01AtanH3 q11EdgeS003G032082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f2b6e4bac044d9b : q11EdgeS003G032082P01AtanH2 = N3.frac (19126882745613622913113133721283033412867083545688605003873455914868493637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanH2_exact : hsum (-q11EdgeS003G032082P01AtanDown ^ 2) 2 4 = q11EdgeS003G032082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge8 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (-105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P01AtanH2 = N3.frac (19126882745613622913113133721283033412867083545688605003873455914868493637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f2b6e4bac044d9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P01AtanH3 = N3.frac (9040592454148208366322691159394352789556794731839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_a1bf08d5028cee70
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-105261413208305265025 : Int) * (9040592454148208366322691159394352789556794731839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-951625537963981131201905789776228265478105033541305407412246700630975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH3) = N3.frac (-951625537963981131201905789776228265478105033541305407412246700630975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-951625537963981131201905789776228265478105033541305407412246700630975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19126882745613622913113133721283033412867083545688605003873455914868493637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH3)) = N3.frac (19126882745613622913113133721283033412867083545688605003873455914868493637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19126882745613622913113133721283033412867083545688605003873455914868493637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19126882745613622913113133721283033412867083545688605003873455914868493637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH3)) = q11EdgeS003G032082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P01AtanDown ^ 2) 2 3 q11EdgeS003G032082P01AtanH3 q11EdgeS003G032082P01AtanH2 q11EdgeS003G032082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5efd5b79fd0297cc : q11EdgeS003G032082P01AtanH1 = N3.frac (1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanH1_exact : hsum (-q11EdgeS003G032082P01AtanDown ^ 2) 1 5 = q11EdgeS003G032082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge8 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (-105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P01AtanH1 = N3.frac (1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5efd5b79fd0297cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P01AtanH2 = N3.frac (19126882745613622913113133721283033412867083545688605003873455914868493637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_2f2b6e4bac044d9b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-105261413208305265025 : Int) * (19126882745613622913113133721283033412867083545688605003873455914868493637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-402664541614567975862122012305328827516945670662288140758014400849333347064292897215562229185 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH2) = N3.frac (-402664541614567975862122012305328827516945670662288140758014400849333347064292897215562229185) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-402664541614567975862122012305328827516945670662288140758014400849333347064292897215562229185 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH2)) = N3.frac (1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH2)) = q11EdgeS003G032082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P01AtanDown ^ 2) 1 4 q11EdgeS003G032082P01AtanH2 q11EdgeS003G032082P01AtanH1 q11EdgeS003G032082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5636b6f3179a958b : q11EdgeS003G032082P01AtanH0 = N3.frac (1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanH0_exact : hsum (-q11EdgeS003G032082P01AtanDown ^ 2) 0 6 = q11EdgeS003G032082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge8 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (-105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G032082P01AtanH0 = N3.frac (1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5636b6f3179a958b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G032082P01AtanH1 = N3.frac (1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_5efd5b79fd0297cc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-105261413208305265025 : Int) * (1926991887402644139185270745664126462083517213174598609741142811407481747337810578412566633404991 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-202837889308941777833243013774920385061547178188003132143672441563669347473096008457106781528340590274181668412739775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH1) = N3.frac (-202837889308941777833243013774920385061547178188003132143672441563669347473096008457106781528340590274181668412739775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-202837889308941777833243013774920385061547178188003132143672441563669347473096008457106781528340590274181668412739775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH1)) = N3.frac (1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G032082P01AtanDown ^ 2)) * q11EdgeS003G032082P01AtanH1)) = q11EdgeS003G032082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G032082P01AtanDown ^ 2) 0 5 q11EdgeS003G032082P01AtanH1 q11EdgeS003G032082P01AtanH0 q11EdgeS003G032082P01AtanH1_exact hBridge33
theorem q11EdgeS003G032082P01AtanP0_exact : (q11EdgeS003G032082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G032082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G032082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_11e4bea23b1486b4 : q11EdgeS003G032082P01AtanP1 = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanP1_exact : (q11EdgeS003G032082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G032082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G032082P01AtanP1 = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_11e4bea23b1486b4
  have hBridge2 : q11EdgeS003G032082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge10 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (105261413208305265025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P01AtanP0 * (q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105261413208305265025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (105261413208305265025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P01AtanP0 * (q11EdgeS003G032082P01AtanDown ^ 2)) = q11EdgeS003G032082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01AtanDown ^ 2) 0 q11EdgeS003G032082P01AtanP0 q11EdgeS003G032082P01AtanP1 q11EdgeS003G032082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f8ce9a6fb1341e1e : q11EdgeS003G032082P01AtanP2 = N3.frac (11079965110609582107133044087135488250625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanP2_exact : (q11EdgeS003G032082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G032082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G032082P01AtanP2 = N3.frac (11079965110609582107133044087135488250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8ce9a6fb1341e1e
  have hBridge2 : q11EdgeS003G032082P01AtanP1 = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_11e4bea23b1486b4
  have hBridge3 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge10 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105261413208305265025 : Int) * (105261413208305265025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11079965110609582107133044087135488250625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P01AtanP1 * (q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (11079965110609582107133044087135488250625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11079965110609582107133044087135488250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11079965110609582107133044087135488250625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P01AtanP1 * (q11EdgeS003G032082P01AtanDown ^ 2)) = q11EdgeS003G032082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01AtanDown ^ 2) 1 q11EdgeS003G032082P01AtanP1 q11EdgeS003G032082P01AtanP2 q11EdgeS003G032082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e2ca52cdf10f1a15 : q11EdgeS003G032082P01AtanP3 = N3.frac (1166292785841480972769624039734023307211452706254214246890625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanP3_exact : (q11EdgeS003G032082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G032082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G032082P01AtanP3 = N3.frac (1166292785841480972769624039734023307211452706254214246890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e2ca52cdf10f1a15
  have hBridge2 : q11EdgeS003G032082P01AtanP2 = N3.frac (11079965110609582107133044087135488250625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f8ce9a6fb1341e1e
  have hBridge3 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge10 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11079965110609582107133044087135488250625 : Int) * (105261413208305265025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1166292785841480972769624039734023307211452706254214246890625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P01AtanP2 * (q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (1166292785841480972769624039734023307211452706254214246890625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1166292785841480972769624039734023307211452706254214246890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1166292785841480972769624039734023307211452706254214246890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P01AtanP2 * (q11EdgeS003G032082P01AtanDown ^ 2)) = q11EdgeS003G032082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01AtanDown ^ 2) 2 q11EdgeS003G032082P01AtanP2 q11EdgeS003G032082P01AtanP3 q11EdgeS003G032082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c3543fe069c4126c : q11EdgeS003G032082P01AtanP4 = N3.frac (122765626852325609057800411572442781358417457161201178523975617674807422812890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanP4_exact : (q11EdgeS003G032082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G032082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G032082P01AtanP4 = N3.frac (122765626852325609057800411572442781358417457161201178523975617674807422812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c3543fe069c4126c
  have hBridge2 : q11EdgeS003G032082P01AtanP3 = N3.frac (1166292785841480972769624039734023307211452706254214246890625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e2ca52cdf10f1a15
  have hBridge3 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge10 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1166292785841480972769624039734023307211452706254214246890625 : Int) * (105261413208305265025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (122765626852325609057800411572442781358417457161201178523975617674807422812890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P01AtanP3 * (q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (122765626852325609057800411572442781358417457161201178523975617674807422812890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122765626852325609057800411572442781358417457161201178523975617674807422812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (122765626852325609057800411572442781358417457161201178523975617674807422812890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P01AtanP3 * (q11EdgeS003G032082P01AtanDown ^ 2)) = q11EdgeS003G032082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01AtanDown ^ 2) 3 q11EdgeS003G032082P01AtanP3 q11EdgeS003G032082P01AtanP4 q11EdgeS003G032082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7cc72f861e4a5356 : q11EdgeS003G032082P01AtanP5 = N3.frac (12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanP5_exact : (q11EdgeS003G032082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G032082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G032082P01AtanP5 = N3.frac (12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7cc72f861e4a5356
  have hBridge2 : q11EdgeS003G032082P01AtanP4 = N3.frac (122765626852325609057800411572442781358417457161201178523975617674807422812890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_c3543fe069c4126c
  have hBridge3 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge10 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122765626852325609057800411572442781358417457161201178523975617674807422812890625 : Int) * (105261413208305265025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P01AtanP4 * (q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P01AtanP4 * (q11EdgeS003G032082P01AtanDown ^ 2)) = q11EdgeS003G032082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01AtanDown ^ 2) 4 q11EdgeS003G032082P01AtanP4 q11EdgeS003G032082P01AtanP5 q11EdgeS003G032082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39377bdfa98e60d3 : q11EdgeS003G032082P01AtanP6 = N3.frac (1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanP6_exact : (q11EdgeS003G032082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G032082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G032082P01AtanP6 = N3.frac (1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_39377bdfa98e60d3
  have hBridge2 : q11EdgeS003G032082P01AtanP5 = N3.frac (12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7cc72f861e4a5356
  have hBridge3 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-10259698495 : Int) * (-10259698495 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (105261413208305265025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G032082P01AtanDown ^ 2) = (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanDown) := pow_two q11EdgeS003G032082P01AtanDown
  have hBridge10 : (q11EdgeS003G032082P01AtanDown ^ 2) = N3.frac (105261413208305265025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12922483375879262382943612526476534303588851542168282757249523533777083184562136276829537626962890625 : Int) * (105261413208305265025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G032082P01AtanP5 * (q11EdgeS003G032082P01AtanDown ^ 2)) = N3.frac (1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G032082P01AtanP5 * (q11EdgeS003G032082P01AtanDown ^ 2)) = q11EdgeS003G032082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G032082P01AtanDown ^ 2) 5 q11EdgeS003G032082P01AtanP5 q11EdgeS003G032082P01AtanP6 q11EdgeS003G032082P01AtanP5_exact hBridge19
def q11EdgeS003G032082P01AtanSeries : QI := ⟨((-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355 : Rat) / (9009 * 2 ^ 507)), ((-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS003G032082P01AtanShifted : QI := ⟨((407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297 : Rat) / (4295825958251953125 * 2 ^ 507)), ((407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G032082P01AtanPositive : QI := ⟨((2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS003G032082P01AtanValue : QI := ⟨((1478268952829 : Rat) / 1099511627776), ((1478268952831 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_ce4afdab7aadde21 : q11EdgeS003G032082P01AtanSeries.lo = N3.frac (-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_79a5682b355ca27e : q11EdgeS003G032082P01AtanSeries.hi = N3.frac (-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanSeries_exact : atser q11EdgeS003G032082P01AtanRatio = q11EdgeS003G032082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G032082P01AtanRatio q11EdgeS003G032082P01AtanDown q11EdgeS003G032082P01AtanUp q11EdgeS003G032082P01AtanH0 q11EdgeS003G032082P01AtanP6 q11EdgeS003G032082P01AtanSeries
    q11EdgeS003G032082P01AtanDown_exact q11EdgeS003G032082P01AtanUp_exact q11EdgeS003G032082P01AtanH0_exact q11EdgeS003G032082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P01AtanDown = N3.frac (-10259698495) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G032082P01AtanUp = N3.frac (-20519396989) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G032082P01AtanH0 = N3.frac (1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_5636b6f3179a958b
  have hBridge7 : q11EdgeS003G032082P01AtanP6 = N3.frac (1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_39377bdfa98e60d3
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-10259698495 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10259698494 rfl
  have hBridge11 : q11EdgeS003G032082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-10259698495 : Int) * (1747354940933179000245166743507794639097835048945495487484699036623542582661971189028988430155127437910781382957675163457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (-17927334857722950484380941869390971679521126409424351389976058041574509716905438901814073108234973591266449699004878523218661897215 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanH0) = N3.frac (-17927334857722950484380941869390971679521126409424351389976058041574509716905438901814073108234973591266449699004878523218661897215) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G032082P01AtanDown) = N3.frac (10259698495) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-10259698495) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (10259698495 : Int) * (1360238862305882600220078196942002159097337791928442055938364943640128742783960102829323076475924367884667642480712890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (13955640608440175943124622945948173153977707102354860109005548625025388683946837577138051209588811140920150945134568110472412109375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G032082P01AtanDown) * q11EdgeS003G032082P01AtanP6) = N3.frac (13955640608440175943124622945948173153977707102354860109005548625025388683946837577138051209588811140920150945134568110472412109375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13955640608440175943124622945948173153977707102354860109005548625025388683946837577138051209588811140920150945134568110472412109375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (13955640608440175943124622945948173153977707102354860109005548625025388683946837577138051209588811140920150945134568110472412109375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G032082P01AtanDown) * q11EdgeS003G032082P01AtanP6) / (13 : Rat)) = N3.frac (13955640608440175943124622945948173153977707102354860109005548625025388683946837577138051209588811140920150945134568110472412109375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-17927334857722950484380941869390971679521126409424351389976058041574509716905438901814073108234973591266449699004878523218661897215 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (13955640608440175943124622945948173153977707102354860109005548625025388683946837577138051209588811140920150945134568110472412109375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanH0) - (((-q11EdgeS003G032082P01AtanDown) * q11EdgeS003G032082P01AtanP6) / (13 : Rat))) = N3.frac (-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-17927334857722950484380941869390971679521126409424351389976058041574509716905438901814073108234973591266449699004878523218661897215 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (13955640608440175943124622945948173153977707102354860109005548625025388683946837577138051209588811140920150945134568110472412109375 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-70436658455730545607548462669776474804199735910326643451011379202686827164672275055626809236531573148227796416361797763725448070320178257745410555005727605 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanH0) + (((-q11EdgeS003G032082P01AtanDown) * q11EdgeS003G032082P01AtanP6) / (13 : Rat))) = N3.frac (-70436658455730545607548462669776474804199735910326643451011379202686827164672275055626809236531573148227796416361797763725448070320178257745410555005727605) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-20519396989 : Int) * 549755813888 - (-10259698495 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS003G032082P01AtanUp - q11EdgeS003G032082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-70436658455730545607548462669776474804199735910326643451011379202686827164672275055626809236531573148227796416361797763725448070320178257745410555005727605 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanH0) + (((-q11EdgeS003G032082P01AtanDown) * q11EdgeS003G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P01AtanUp - q11EdgeS003G032082P01AtanDown)) = N3.frac (-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G032082P01AtanSeries.lo = N3.frac (-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce4afdab7aadde21
  have hBridge53 : q11EdgeS003G032082P01AtanSeries.hi = N3.frac (-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79a5682b355ca27e
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanH0) - (((-q11EdgeS003G032082P01AtanDown) * q11EdgeS003G032082P01AtanP6) / (13 : Rat))) = q11EdgeS003G032082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G032082P01AtanDown * q11EdgeS003G032082P01AtanH0) + (((-q11EdgeS003G032082P01AtanDown) * q11EdgeS003G032082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G032082P01AtanUp - q11EdgeS003G032082P01AtanDown)) = q11EdgeS003G032082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_2cee258b2e7cfe65 : q11EdgeS003G032082P01AtanShifted.lo = N3.frac (407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b04250f43fce88cc : q11EdgeS003G032082P01AtanShifted.hi = N3.frac (407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanShifted_exact : atanS q11EdgeS003G032082P01AtanReduced = q11EdgeS003G032082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G032082P01AtanReduced q11EdgeS003G032082P01AtanRatio q11EdgeS003G032082P01AtanIndex q11EdgeS003G032082P01AtanSeries q11EdgeS003G032082P01AtanShifted
    q11EdgeS003G032082P01AtanIndex_exact q11EdgeS003G032082P01AtanRatio_exact q11EdgeS003G032082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G032082P01AtanSeries.lo = N3.frac (-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ce4afdab7aadde21
  have hBridge9 : q11EdgeS003G032082P01AtanSeries.hi = N3.frac (-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_79a5682b355ca27e
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-70436658455730545607567805187659772888056906637729727619002792304730691000783356746021094425247523465109709755338287855966763399530134769146525318189321355 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G032082P01AtanSeries.lo) = N3.frac (407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (-70436658452297460562407254904576668963964550943470061338307677408486370005338171784749457128174171087375867806964961725825942178515357601874474500034491253 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G032082P01AtanSeries.hi) = N3.frac (407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G032082P01AtanShifted.lo = N3.frac (407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cee258b2e7cfe65
  have hBridge21 : q11EdgeS003G032082P01AtanShifted.hi = N3.frac (407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b04250f43fce88cc
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G032082P01AtanSeries.lo) = q11EdgeS003G032082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G032082P01AtanSeries.hi) = q11EdgeS003G032082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G032082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_10ada392404d7f75 : q11EdgeS003G032082P01AtanPositive.lo = N3.frac (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9aaf1c32b5106423 : q11EdgeS003G032082P01AtanPositive.hi = N3.frac (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G032082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G032082P01AtanPositive_exact : atanP q11EdgeS003G032082P01AtanMagnitude = q11EdgeS003G032082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G032082P01AtanMagnitude q11EdgeS003G032082P01AtanReduced q11EdgeS003G032082P01AtanShifted q11EdgeS003G032082P01AtanPositive
    q11EdgeS003G032082P01AtanReduced_exact q11EdgeS003G032082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P01AtanMagnitude = N3.frac (1256217334951709090903) (289260883412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (289260883412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289260883412499999999 rfl
  have hInt7 : (1 : Int) * 289260883412500000000 < (1256217334951709090903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 966956451539209090902 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G032082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G032082P01AtanShifted.lo = N3.frac (407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2cee258b2e7cfe65
  have hBridge24 : q11EdgeS003G032082P01AtanShifted.hi = N3.frac (407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b04250f43fce88cc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (407356475748683229966468748294336649837501529453969289315842494940174976648056802790773992985557274273674391706108455605320459587932263503522088023875053761961603756161799 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P01AtanShifted.hi) = N3.frac (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (407356475747046207446064893859542983234665275741881684070324303929889777725093823580551165524192223518002248105937877511126743641656120682553034462761871804935854646658297 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P01AtanShifted.lo) = N3.frac (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G032082P01AtanPositive.lo = N3.frac (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10ada392404d7f75
  have hBridge46 : q11EdgeS003G032082P01AtanPositive.hi = N3.frac (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9aaf1c32b5106423
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G032082P01AtanShifted.hi) = q11EdgeS003G032082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G032082P01AtanShifted.lo) = q11EdgeS003G032082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G032082P01AtanValue_exact : atanI q11EdgeS003G032082P01AtanArgument = q11EdgeS003G032082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G032082P01AtanArgument q11EdgeS003G032082P01AtanMagnitude q11EdgeS003G032082P01AtanPositive q11EdgeS003G032082P01AtanValue
    q11EdgeS003G032082P01AtanMagnitude_exact q11EdgeS003G032082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P01AtanArgument = N3.frac (1256217334951709090903) (289260883412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (289260883412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289260883412499999999 rfl
  have hInt7 : (0 : Int) * 289260883412500000000 ≤ (1256217334951709090903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1256217334951709090903 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G032082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G032082P01AtanPositive.lo = N3.frac (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_10ada392404d7f75
  have hBridge10 : q11EdgeS003G032082P01AtanPositive.hi = N3.frac (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9aaf1c32b5106423
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1478268952829 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1463436435364151512002438133299848830815508379665057939461931614208508385146321191313977945556249733334145886889790869844777340727601343539062581874832551962030907857043456 rfl
  have hInt13 : (2419959561661045399180622148661888747736892124590455339332568433608728484556130410662424975239526630937101588029957595958428223939867064549102884141483215786803645234578681 : Int) * 1099511627776 < ((1478268952829 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 336488856782842024798637671065375825087795343040140466815837668944449950535423990872507666123686213429302485748465275157788471297659978849696982642543448037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS003G032082P01AtanPositive.lo) = N3.frac (1478268952829) 1099511627776 := root129_rdn_cert (1478268952829 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1478268952831 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1463436449227564076924569213678072680103253386674136678560297506160092754491533297122890380973793629808517799587869194294597655389709766234298764554907942237953751030693887 rfl
  have hInt17 : (2419959561662682421710025629557417382023733757324369067857603143232539675510482236288412594379300407603706159688527853786439181749334488095084766762722704355773192166669063 : Int) * 1099511627776 ≤ (1478268952831 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 336488842919429459876506590687151975800050336031061727717471776992865581190211885063595230706142316954930573050386950707968156635551556154460799962468057762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS003G032082P01AtanPositive.hi) = N3.frac (1478268952831) 1099511627776 := root129_rup_cert (1478268952831 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G032082P01AtanValue.lo = N3.frac (1478268952829) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G032082P01AtanValue.hi = N3.frac (1478268952831) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1478268952829 : Int) * 1099511627776 = (1478268952829 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G032082P01AtanPositive.lo) = q11EdgeS003G032082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1478268952831 : Int) * 1099511627776 = (1478268952831 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G032082P01AtanPositive.hi) = q11EdgeS003G032082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G032082P01 : EV := ⟨⟨((-13820752915 : Rat) / 1099511627776), ((-13820752911 : Rat) / 1099511627776)⟩, ⟨((375981671755 : Rat) / 549755813888), ((751963343511 : Rat) / 1099511627776)⟩, ⟨((1478268952829 : Rat) / 1099511627776), ((1478268952831 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G032082P01AtU_exact : edge q11EdgeS003G032082P01U q11EdgeS003G032082Y = q11EdgeS003G032082P01 := by
  refine q11Edge082_exact q11EdgeS003G032082P01U q11EdgeS003G032082Y q11EdgeS003G032082P01LogArgument q11EdgeS003G032082P01AtanArgument q11EdgeS003G032082P01LogValue q11EdgeS003G032082P01AtanValue q11EdgeS003G032082P01
    q11EdgeS003G032082P01LogArgument_exact q11EdgeS003G032082P01AtanArgument_exact q11EdgeS003G032082P01LogValue_exact q11EdgeS003G032082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G032082P01U = N3.frac (1256217334951709090903) (650528684402686422500) := rfl
  have hBridge5 : q11EdgeS003G032082Y = N3.frac (115704353365000000) (260211473761074569) := rfl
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
  have hInt17 : 0 < (650528684402686422500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 650528684402686422499 rfl
  have hInt18 : (0 : Int) * 650528684402686422500 ≤ (1256217334951709090903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1256217334951709090903 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G032082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (260211473761074569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 260211473761074568 rfl
  have hInt22 : (0 : Int) * 260211473761074569 ≤ (115704353365000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115704353365000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G032082P01LogValue.lo = N3.frac (375981671755) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G032082P01LogValue.hi = N3.frac (751963343511) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (375981671755 : Int) * (549755813888 : Int) = (375981671755 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.lo) = N3.frac (375981671755) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (751963343511 : Int) * (1099511627776 : Int) = (751963343511 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.hi) = N3.frac (751963343511) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G032082P01AtanValue.lo = N3.frac (1478268952829) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G032082P01AtanValue.hi = N3.frac (1478268952831) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((375981671755 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173774142133 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.lo) - (1 : Rat)) = N3.frac (-173774142133) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1256217334951709090903 : Int) * (-173774142133 : Int) * (357631926351288765335134535680000 : Int) = (-218298089713836764253846139316099 : Int) * 650528684402686422500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.lo) - (1 : Rat))) = N3.frac (-218298089713836764253846139316099) (357631926351288765335134535680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (115704353365000000 : Int) * (1478268952829 : Int) * (4470399079391109566689181696 : Int) = (2672533645103673944056015625 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G032082Y * q11EdgeS003G032082P01AtanValue.lo) = N3.frac (2672533645103673944056015625) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (357631926351288765335134535680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-218298089713836764253846139316099 : Int) * 4470399079391109566689181696 + (2672533645103673944056015625 : Int) * 357631926351288765335134535680000) * (357631926351288765335134535680000 : Int) = (-4495398105542848729364889316099 : Int) * 357631926351288765335134535680000 * 4470399079391109566689181696 := rfl
  have hBridge57 : ((q11EdgeS003G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P01AtanValue.lo)) = N3.frac (-4495398105542848729364889316099) (357631926351288765335134535680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((751963343511 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-347548284265 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.hi) - (1 : Rat)) = N3.frac (-347548284265) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (650528684402686422500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (143052770540515506134053814272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1256217334951709090903 : Int) * (-347548284265 : Int) * (143052770540515506134053814272000 : Int) = (-87319235885283462234548113908259 : Int) * 650528684402686422500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.hi) - (1 : Rat))) = N3.frac (-87319235885283462234548113908259) (143052770540515506134053814272000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (260211473761074569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (115704353365000000 : Int) * (1478268952831 : Int) * (4470399079391109566689181696 : Int) = (2672533645107289705098671875 : Int) * 260211473761074569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G032082Y * q11EdgeS003G032082P01AtanValue.hi) = N3.frac (2672533645107289705098671875) (4470399079391109566689181696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (143052770540515506134053814272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4470399079391109566689181696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (143052770540515506134053814272000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-87319235885283462234548113908259 : Int) * 4470399079391109566689181696 + (2672533645107289705098671875 : Int) * 143052770540515506134053814272000) * (143052770540515506134053814272000 : Int) = (-1798159241850191671390613908259 : Int) * 143052770540515506134053814272000 * 4470399079391109566689181696 := rfl
  have hBridge77 : ((q11EdgeS003G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P01AtanValue.hi)) = N3.frac (-1798159241850191671390613908259) (143052770540515506134053814272000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (357631926351288765335134535680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-13820752915 : Int) * 357631926351288765335134535680000 ≤ (-4495398105542848729364889316099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90075262972188843310448614834176 rfl
  have hInt80 : (-4495398105542848729364889316099 : Int) * 1099511627776 < ((-13820752915 : Int)+1) * 357631926351288765335134535680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267556663379099922024685920845823 rfl
  have hBridge81 : (rdn ((q11EdgeS003G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P01AtanValue.lo))) = N3.frac (-13820752915) 1099511627776 := root129_rdn_cert (-13820752915 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (143052770540515506134053814272000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-13820752911 : Int)-1) * 143052770540515506134053814272000 < (-1798159241850191671390613908259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10335188835086128166652939862015 rfl
  have hInt84 : (-1798159241850191671390613908259 : Int) * 1099511627776 ≤ (-13820752911 : Int) * 143052770540515506134053814272000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 132717581705429377967400874409984 rfl
  have hBridge85 : (rup ((q11EdgeS003G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P01AtanValue.hi))) = N3.frac (-13820752911) 1099511627776 := root129_rup_cert (-13820752911 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G032082P01.g.lo = N3.frac (-13820752915) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-13820752915 : Int) * 1099511627776 = (-13820752915 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P01AtanValue.lo))) = q11EdgeS003G032082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G032082P01.g.hi = N3.frac (-13820752911) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-13820752911 : Int) * 1099511627776 = (-13820752911 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G032082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G032082Y * q11EdgeS003G032082P01AtanValue.hi))) = q11EdgeS003G032082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G032082P01.l.lo = N3.frac (375981671755) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (375981671755 : Int) * 549755813888 = (375981671755 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.lo) = q11EdgeS003G032082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G032082P01.l.hi = N3.frac (751963343511) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (751963343511 : Int) * 1099511627776 = (751963343511 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G032082P01LogValue.hi) = q11EdgeS003G032082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G032082P01.a.lo = N3.frac (1478268952829) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1478268952829 : Int) * 1099511627776 = (1478268952829 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G032082P01AtanValue.lo = q11EdgeS003G032082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G032082P01.a.hi = N3.frac (1478268952831) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1478268952831 : Int) * 1099511627776 = (1478268952831 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G032082P01AtanValue.hi = q11EdgeS003G032082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G032082P01_exact : edge (q11EdgeS003G032082X - pinnedEdge 1) q11EdgeS003G032082Y = q11EdgeS003G032082P01 := by
  rw [q11EdgeS003G032082P01U_exact]
  exact q11EdgeS003G032082P01AtU_exact

end Li2Lean.P0.Q11Data
end
