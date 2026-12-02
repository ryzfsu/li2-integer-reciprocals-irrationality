/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G019.Coordinates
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
def q11EdgeS001G019082P03U : Rat := ((139045569909030261711 : Rat) / 78287932263892851250)
def q11EdgeS001G019082P03LogArgument : Rat := ((19400423096098935941370599449369152647521 : Rat) / 6129000338155875257531666940854626562500)
def q11EdgeS001G019082P03AtanArgument : Rat := ((139045569909030261711 : Rat) / 8170225503125000000)
theorem q11EdgeS001G019082P03U_exact : q11EdgeS001G019082X - pinnedEdge 3 = q11EdgeS001G019082P03U := by
  have hBridge1 : q11EdgeS001G019082X = N3.frac (751902110295853174969) (313151729055571405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313151729055571405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78287932263892851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751902110295853174969 : Int) * 32 - (20 : Int) * 313151729055571405000) * (78287932263892851250 : Int) = (139045569909030261711 : Int) * 313151729055571405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G019082X - pinnedEdge 3) = N3.frac (139045569909030261711) (78287932263892851250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G019082P03U = N3.frac (139045569909030261711) (78287932263892851250) := rfl
  have hInt9 : (78287932263892851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78287932263892851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139045569909030261711 : Int) * 78287932263892851250 = (139045569909030261711 : Int) * 78287932263892851250 := rfl
  have hBridge12 : (q11EdgeS001G019082X - pinnedEdge 3) = q11EdgeS001G019082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G019082P03LogArgument_exact : q11EdgeS001G019082P03U ^ 2 + q11EdgeS001G019082Y ^ 2 = q11EdgeS001G019082P03LogArgument := by
  have hBridge1 : q11EdgeS001G019082P03U = N3.frac (139045569909030261711) (78287932263892851250) := rfl
  have hInt2 : (78287932263892851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78287932263892851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6129000338155875257531666940854626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139045569909030261711 : Int) * (139045569909030261711 : Int) * (6129000338155875257531666940854626562500 : Int) = (19333670511327021781985833824369152647521 : Int) * 78287932263892851250 * 78287932263892851250 := rfl
  have hBridge6 : (q11EdgeS001G019082P03U * q11EdgeS001G019082P03U) = N3.frac (19333670511327021781985833824369152647521) (6129000338155875257531666940854626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03U ^ 2) = (q11EdgeS001G019082P03U * q11EdgeS001G019082P03U) := pow_two q11EdgeS001G019082P03U
  have hBridge8 : (q11EdgeS001G019082P03U ^ 2) = N3.frac (19333670511327021781985833824369152647521) (6129000338155875257531666940854626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt10 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6536180402500000 : Int) * (6536180402500000 : Int) * (3922560216419760164820266842146961 : Int) = (42721654254025062006250000000000 : Int) * 62630345811114281 * 62630345811114281 := rfl
  have hBridge14 : (q11EdgeS001G019082Y * q11EdgeS001G019082Y) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G019082Y ^ 2) = (q11EdgeS001G019082Y * q11EdgeS001G019082Y) := pow_two q11EdgeS001G019082Y
  have hBridge16 : (q11EdgeS001G019082Y ^ 2) = N3.frac (42721654254025062006250000000000) (3922560216419760164820266842146961) := hBridge15.trans hBridge14
  have hInt17 : (6129000338155875257531666940854626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3922560216419760164820266842146961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6129000338155875257531666940854626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19333670511327021781985833824369152647521 : Int) * 3922560216419760164820266842146961 + (42721654254025062006250000000000 : Int) * 6129000338155875257531666940854626562500) * (6129000338155875257531666940854626562500 : Int) = (19400423096098935941370599449369152647521 : Int) * 6129000338155875257531666940854626562500 * 3922560216419760164820266842146961 := rfl
  have hBridge21 : ((q11EdgeS001G019082P03U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = N3.frac (19400423096098935941370599449369152647521) (6129000338155875257531666940854626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G019082P03LogArgument = N3.frac (19400423096098935941370599449369152647521) (6129000338155875257531666940854626562500) := rfl
  have hInt23 : (6129000338155875257531666940854626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6129000338155875257531666940854626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19400423096098935941370599449369152647521 : Int) * 6129000338155875257531666940854626562500 = (19400423096098935941370599449369152647521 : Int) * 6129000338155875257531666940854626562500 := rfl
  have hBridge26 : ((q11EdgeS001G019082P03U ^ 2) + (q11EdgeS001G019082Y ^ 2)) = q11EdgeS001G019082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G019082P03AtanArgument_exact : q11EdgeS001G019082P03U / q11EdgeS001G019082Y = q11EdgeS001G019082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G019082P03U = N3.frac (139045569909030261711) (78287932263892851250) := rfl
  have hBridge2 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
  have hInt3 : (78287932263892851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8170225503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6536180402500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139045569909030261711 : Int) * 62630345811114281 * (8170225503125000000 : Int) = (139045569909030261711 : Int) * 78287932263892851250 * (6536180402500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G019082P03U / q11EdgeS001G019082Y) = N3.frac (139045569909030261711) (8170225503125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G019082P03AtanArgument = N3.frac (139045569909030261711) (8170225503125000000) := rfl
  have hInt10 : (8170225503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8170225503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139045569909030261711 : Int) * 8170225503125000000 = (139045569909030261711 : Int) * 8170225503125000000 := rfl
  have hBridge13 : (q11EdgeS001G019082P03U / q11EdgeS001G019082Y) = q11EdgeS001G019082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G019082P03LogK : Int := 2
def q11EdgeS001G019082P03LogDown : Rat := ((870084418381 : Rat) / 1099511627776)
def q11EdgeS001G019082P03LogUp : Rat := ((435042209191 : Rat) / 549755813888)
def q11EdgeS001G019082P03LogY : Rat := ((-229427209395 : Rat) / 1969596046157)
theorem q11EdgeS001G019082P03LogK_exact : logRed q11EdgeS001G019082P03LogArgument = q11EdgeS001G019082P03LogK := by
  have hBridge1 : q11EdgeS001G019082P03LogArgument = N3.frac (19400423096098935941370599449369152647521) (6129000338155875257531666940854626562500) := rfl
  have hInt2 : (6129000338155875257531666940854626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (980203965108840442259863851726166267381 : Int) * 19400423096098935941370599449369152647521 + (-3102687321650082683764066366090541389701 : Int) * 6129000338155875257531666940854626562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G019082P03LogArgument.num = (19400423096098935941370599449369152647521 : Int) ∧ q11EdgeS001G019082P03LogArgument.den = (6129000338155875257531666940854626562500 : Nat) := N3.canonical hInt2 (980203965108840442259863851726166267381) (-3102687321650082683764066366090541389701) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19400423096098935941370599449369152647521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19400423096098935941370599449369152647521 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19400423096098935941370599449369152647521 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6129000338155875257531666940854626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6129000338155875257531666940854626562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6129000338155875257531666940854626562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6129000338155875257531666940854626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12258000676311750515063333881709253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19400423096098935941370599449369152647521 : Int) * 1 * (12258000676311750515063333881709253125000 : Int) = (19400423096098935941370599449369152647521 : Int) * 6129000338155875257531666940854626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G019082P03LogArgument / pow2z (1 : Int)) = N3.frac (19400423096098935941370599449369152647521) (12258000676311750515063333881709253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12258000676311750515063333881709253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12258000676311750515063333881709253124999 rfl
  have hInt41 : (4 : Int) * 12258000676311750515063333881709253125000 < (19400423096098935941370599449369152647521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9169266583049805763858462821270445442562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G019082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G019082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G019082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19400423096098935941370599449369152647521 : Int) - (Nat.log2 6129000338155875257531666940854626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G019082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G019082P03LogDown_exact : rdn (q11EdgeS001G019082P03LogArgument / pow2z q11EdgeS001G019082P03LogK) = q11EdgeS001G019082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogArgument = N3.frac (19400423096098935941370599449369152647521) (6129000338155875257531666940854626562500) := rfl
  have hInt10 : (6129000338155875257531666940854626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19400423096098935941370599449369152647521 : Int) * 1 * (24516001352623501030126667763418506250000 : Int) = (19400423096098935941370599449369152647521 : Int) * 6129000338155875257531666940854626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P03LogArgument / pow2z q11EdgeS001G019082P03LogK) = N3.frac (19400423096098935941370599449369152647521) (24516001352623501030126667763418506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24516001352623501030126667763418506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870084418381 : Int) * 24516001352623501030126667763418506250000 ≤ (19400423096098935941370599449369152647521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9618550168222621353153204974571299893296 rfl
  have hInt18 : (19400423096098935941370599449369152647521 : Int) * 1099511627776 < ((870084418381 : Int)+1) * 24516001352623501030126667763418506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14897451184400879676973462788847206356703 rfl
  have hBridge19 : (rdn (q11EdgeS001G019082P03LogArgument / pow2z q11EdgeS001G019082P03LogK)) = N3.frac (870084418381) 1099511627776 := root129_rdn_cert (870084418381 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P03LogDown = N3.frac (870084418381) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870084418381 : Int) * 1099511627776 = (870084418381 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G019082P03LogArgument / pow2z q11EdgeS001G019082P03LogK)) = q11EdgeS001G019082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P03LogUp_exact : rup (q11EdgeS001G019082P03LogArgument / pow2z q11EdgeS001G019082P03LogK) = q11EdgeS001G019082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G019082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G019082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogArgument = N3.frac (19400423096098935941370599449369152647521) (6129000338155875257531666940854626562500) := rfl
  have hInt10 : (6129000338155875257531666940854626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24516001352623501030126667763418506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19400423096098935941370599449369152647521 : Int) * 1 * (24516001352623501030126667763418506250000 : Int) = (19400423096098935941370599449369152647521 : Int) * 6129000338155875257531666940854626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P03LogArgument / pow2z q11EdgeS001G019082P03LogK) = N3.frac (19400423096098935941370599449369152647521) (24516001352623501030126667763418506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24516001352623501030126667763418506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870084418382 : Int)-1) * 24516001352623501030126667763418506250000 < (19400423096098935941370599449369152647521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9618550168222621353153204974571299893295 rfl
  have hInt18 : (19400423096098935941370599449369152647521 : Int) * 1099511627776 ≤ (870084418382 : Int) * 24516001352623501030126667763418506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14897451184400879676973462788847206356704 rfl
  have hBridge19 : (rup (q11EdgeS001G019082P03LogArgument / pow2z q11EdgeS001G019082P03LogK)) = N3.frac (870084418382) 1099511627776 := root129_rup_cert (870084418382 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G019082P03LogUp = N3.frac (435042209191) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870084418382 : Int) * 549755813888 = (435042209191 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G019082P03LogArgument / pow2z q11EdgeS001G019082P03LogK)) = q11EdgeS001G019082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G019082P03LogY_exact : logCoordinate q11EdgeS001G019082P03LogDown = q11EdgeS001G019082P03LogY := by
  have hBridge1 : q11EdgeS001G019082P03LogDown = N3.frac (870084418381) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870084418381 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-229427209395 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G019082P03LogDown - (1 : Rat)) = N3.frac (-229427209395) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870084418381 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1969596046157 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G019082P03LogDown + (1 : Rat)) = N3.frac (1969596046157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-229427209395 : Int) * 1099511627776 * (1969596046157 : Int) = (-229427209395 : Int) * 1099511627776 * (1969596046157 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G019082P03LogDown - (1 : Rat)) / (q11EdgeS001G019082P03LogDown + (1 : Rat))) = N3.frac (-229427209395) (1969596046157) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G019082P03LogDown = ((q11EdgeS001G019082P03LogDown - (1 : Rat)) / (q11EdgeS001G019082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G019082P03LogDown = N3.frac (-229427209395) (1969596046157) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt23 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-229427209395 : Int) * 1969596046157 = (-229427209395 : Int) * 1969596046157 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G019082P03LogDown = q11EdgeS001G019082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G019082P03LogH0 : Rat := ((67957636692818622945803302226576024774281617342292144440346726079468119878500971156506507279763402336805663101503265046209148 : Rat) / 67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173)
def q11EdgeS001G019082P03LogH1 : Rat := ((17581816267638944122289194523113433650406354706843049169321269987021787242471383024893032962571168397 : Rat) / 52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631)
def q11EdgeS001G019082P03LogH2 : Rat := ((4539280772152217198816214872864464117843894047300594246902324643206995204448 : Rat) / 22476242655012920702236396925235240220979508116433917840977590669441981927865)
def q11EdgeS001G019082P03LogH3 : Rat := ((167305778461968890539683070519839923925351604393511 : Rat) / 1158775702541687993294559188618428537994526859160477)
def q11EdgeS001G019082P03LogH4 : Rat := ((43146126035107154605549364 : Rat) / 384051549918691440172396251)
def q11EdgeS001G019082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P03LogP1 : Rat := ((52636844410777176266025 : Rat) / 3879308585037287274468649)
def q11EdgeS001G019082P03LogP2 : Rat := ((2770637389524364460488409391288972561569300625 : Rat) / 15049035097943999912916353098940630363565283885201)
def q11EdgeS001G019082P03LogP3 : Rat := ((145837609191075809631761796759824053730595929287799864724008198765625 : Rat) / 58379851051981612213601030974636987586959761341386799586954780959589563449)
def q11EdgeS001G019082P03LogP4 : Rat := ((7676431544230384880658958608711217218640902988315607106318624386444261990494404451625390625 : Rat) / 226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401)
def q11EdgeS001G019082P03LogP5 : Rat := ((404063132823636742561603517713261556052297375093388682239777147449617995215502124256376333228968015078019541015625 : Rat) / 878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249)
def q11EdgeS001G019082P03LogP6 : Rat := ((21268608254568959465380586820426648734992168318599015000308068675106275965277529699841598258704528452984319084701557629844757773681640625 : Rat) / 3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601)
theorem q11EdgeS001G019082P03LogH6_exact : hsum (q11EdgeS001G019082P03LogY ^ 2) 6 0 = q11EdgeS001G019082P03LogH6 := by
  have hBridge1 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt2 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge6 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge8 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G019082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G019082P03LogH5_exact : hsum (q11EdgeS001G019082P03LogY ^ 2) 5 1 = q11EdgeS001G019082P03LogH5 := by
  have hBridge1 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt2 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge6 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge8 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52636844410777176266025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3879308585037287274468649 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH6)) = q11EdgeS001G019082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 5 0 q11EdgeS001G019082P03LogH6 q11EdgeS001G019082P03LogH5 q11EdgeS001G019082P03LogH6_exact hBridge32
theorem q11EdgeS001G019082P03LogH4_exact : hsum (q11EdgeS001G019082P03LogY ^ 2) 4 2 = q11EdgeS001G019082P03LogH4 := by
  have hBridge1 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt2 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge6 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge8 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogH4 = N3.frac (43146126035107154605549364) (384051549918691440172396251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42672394435410160019155139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52636844410777176266025 : Int) * (1 : Int) * (42672394435410160019155139 : Int) = (52636844410777176266025 : Int) * 3879308585037287274468649 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH5) = N3.frac (52636844410777176266025) (42672394435410160019155139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42672394435410160019155139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384051549918691440172396251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42672394435410160019155139 + (52636844410777176266025 : Int) * 9) * (384051549918691440172396251 : Int) = (43146126035107154605549364 : Int) * 9 * 42672394435410160019155139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH5)) = N3.frac (43146126035107154605549364) (384051549918691440172396251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384051549918691440172396251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384051549918691440172396251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43146126035107154605549364 : Int) * 384051549918691440172396251 = (43146126035107154605549364 : Int) * 384051549918691440172396251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH5)) = q11EdgeS001G019082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 4 1 q11EdgeS001G019082P03LogH5 q11EdgeS001G019082P03LogH4 q11EdgeS001G019082P03LogH5_exact hBridge32
theorem q11EdgeS001G019082P03LogH3_exact : hsum (q11EdgeS001G019082P03LogY ^ 2) 3 3 = q11EdgeS001G019082P03LogH3 := by
  have hBridge1 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt2 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge6 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge8 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogH3 = N3.frac (167305778461968890539683070519839923925351604393511) (1158775702541687993294559188618428537994526859160477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P03LogH4 = N3.frac (43146126035107154605549364) (384051549918691440172396251) := rfl
  have hInt19 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384051549918691440172396251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (165539386077383999042079884088346933999218122737211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52636844410777176266025 : Int) * (43146126035107154605549364 : Int) * (165539386077383999042079884088346933999218122737211 : Int) = (252341769226413071086169490213284275161925950900 : Int) * 3879308585037287274468649 * 384051549918691440172396251 := rfl
  have hBridge23 : ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH4) = N3.frac (252341769226413071086169490213284275161925950900) (165539386077383999042079884088346933999218122737211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165539386077383999042079884088346933999218122737211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1158775702541687993294559188618428537994526859160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 165539386077383999042079884088346933999218122737211 + (252341769226413071086169490213284275161925950900 : Int) * 7) * (1158775702541687993294559188618428537994526859160477 : Int) = (167305778461968890539683070519839923925351604393511 : Int) * 7 * 165539386077383999042079884088346933999218122737211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH4)) = N3.frac (167305778461968890539683070519839923925351604393511) (1158775702541687993294559188618428537994526859160477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1158775702541687993294559188618428537994526859160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1158775702541687993294559188618428537994526859160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (167305778461968890539683070519839923925351604393511 : Int) * 1158775702541687993294559188618428537994526859160477 = (167305778461968890539683070519839923925351604393511 : Int) * 1158775702541687993294559188618428537994526859160477 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH4)) = q11EdgeS001G019082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 3 2 q11EdgeS001G019082P03LogH4 q11EdgeS001G019082P03LogH3 q11EdgeS001G019082P03LogH4_exact hBridge32
theorem q11EdgeS001G019082P03LogH2_exact : hsum (q11EdgeS001G019082P03LogY ^ 2) 2 4 = q11EdgeS001G019082P03LogH2 := by
  have hBridge1 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt2 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge6 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge8 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogH2 = N3.frac (4539280772152217198816214872864464117843894047300594246902324643206995204448) (22476242655012920702236396925235240220979508116433917840977590669441981927865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P03LogH3 = N3.frac (167305778461968890539683070519839923925351604393511) (1158775702541687993294559188618428537994526859160477) := rfl
  have hInt19 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1158775702541687993294559188618428537994526859160477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4495248531002584140447279385047048044195901623286783568195518133888396385573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52636844410777176266025 : Int) * (167305778461968890539683070519839923925351604393511 : Int) * (4495248531002584140447279385047048044195901623286783568195518133888396385573 : Int) = (8806448229926611673787097563483214729598484802762135741361301863719763775 : Int) * 3879308585037287274468649 * 1158775702541687993294559188618428537994526859160477 := rfl
  have hBridge23 : ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH3) = N3.frac (8806448229926611673787097563483214729598484802762135741361301863719763775) (4495248531002584140447279385047048044195901623286783568195518133888396385573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4495248531002584140447279385047048044195901623286783568195518133888396385573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22476242655012920702236396925235240220979508116433917840977590669441981927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4495248531002584140447279385047048044195901623286783568195518133888396385573 + (8806448229926611673787097563483214729598484802762135741361301863719763775 : Int) * 5) * (22476242655012920702236396925235240220979508116433917840977590669441981927865 : Int) = (4539280772152217198816214872864464117843894047300594246902324643206995204448 : Int) * 5 * 4495248531002584140447279385047048044195901623286783568195518133888396385573 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH3)) = N3.frac (4539280772152217198816214872864464117843894047300594246902324643206995204448) (22476242655012920702236396925235240220979508116433917840977590669441981927865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22476242655012920702236396925235240220979508116433917840977590669441981927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22476242655012920702236396925235240220979508116433917840977590669441981927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4539280772152217198816214872864464117843894047300594246902324643206995204448 : Int) * 22476242655012920702236396925235240220979508116433917840977590669441981927865 = (4539280772152217198816214872864464117843894047300594246902324643206995204448 : Int) * 22476242655012920702236396925235240220979508116433917840977590669441981927865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH3)) = q11EdgeS001G019082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 2 3 q11EdgeS001G019082P03LogH3 q11EdgeS001G019082P03LogH2 q11EdgeS001G019082P03LogH3_exact hBridge32
theorem q11EdgeS001G019082P03LogH1_exact : hsum (q11EdgeS001G019082P03LogY ^ 2) 1 5 = q11EdgeS001G019082P03LogH1 := by
  have hBridge1 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt2 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge6 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge8 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogH1 = N3.frac (17581816267638944122289194523113433650406354706843049169321269987021787242471383024893032962571168397) (52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P03LogH2 = N3.frac (4539280772152217198816214872864464117843894047300594246902324643206995204448) (22476242655012920702236396925235240220979508116433917840977590669441981927865) := rfl
  have hInt19 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22476242655012920702236396925235240220979508116433917840977590669441981927865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17438456218194578879002261236665276350577898408869866125506710634654167333117835743583133175704400877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52636844410777176266025 : Int) * (4539280772152217198816214872864464117843894047300594246902324643206995204448 : Int) * (17438456218194578879002261236665276350577898408869866125506710634654167333117835743583133175704400877 : Int) = (47786683148121747762311095482719099942818765991061014604853117455873303117849093769966595622255840 : Int) * 3879308585037287274468649 * 22476242655012920702236396925235240220979508116433917840977590669441981927865 := rfl
  have hBridge23 : ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH2) = N3.frac (47786683148121747762311095482719099942818765991061014604853117455873303117849093769966595622255840) (17438456218194578879002261236665276350577898408869866125506710634654167333117835743583133175704400877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17438456218194578879002261236665276350577898408869866125506710634654167333117835743583133175704400877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17438456218194578879002261236665276350577898408869866125506710634654167333117835743583133175704400877 + (47786683148121747762311095482719099942818765991061014604853117455873303117849093769966595622255840 : Int) * 3) * (52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631 : Int) = (17581816267638944122289194523113433650406354706843049169321269987021787242471383024893032962571168397 : Int) * 3 * 17438456218194578879002261236665276350577898408869866125506710634654167333117835743583133175704400877 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH2)) = N3.frac (17581816267638944122289194523113433650406354706843049169321269987021787242471383024893032962571168397) (52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17581816267638944122289194523113433650406354706843049169321269987021787242471383024893032962571168397 : Int) * 52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631 = (17581816267638944122289194523113433650406354706843049169321269987021787242471383024893032962571168397 : Int) * 52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH2)) = q11EdgeS001G019082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 1 4 q11EdgeS001G019082P03LogH2 q11EdgeS001G019082P03LogH1 q11EdgeS001G019082P03LogH2_exact hBridge32
theorem q11EdgeS001G019082P03LogH0_exact : hsum (q11EdgeS001G019082P03LogY ^ 2) 0 6 = q11EdgeS001G019082P03LogH0 := by
  have hBridge1 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt2 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge6 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge8 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G019082P03LogH0 = N3.frac (67957636692818622945803302226576024774281617342292144440346726079468119878500971156506507279763402336805663101503265046209148) (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G019082P03LogH1 = N3.frac (17581816267638944122289194523113433650406354706843049169321269987021787242471383024893032962571168397) (52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631) := rfl
  have hInt19 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52636844410777176266025 : Int) * (17581816267638944122289194523113433650406354706843049169321269987021787242471383024893032962571168397 : Int) * (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 : Int) = (308483775779527396712813860591060097670658601633769379130179799359869038984737874992745207898687960482562138336033981603975 : Int) * 3879308585037287274468649 * 52315368654583736637006783709995829051733695226609598376520131903962501999353507230749399527113202631 := rfl
  have hBridge23 : ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH1) = N3.frac (308483775779527396712813860591060097670658601633769379130179799359869038984737874992745207898687960482562138336033981603975) (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 + (308483775779527396712813860591060097670658601633769379130179799359869038984737874992745207898687960482562138336033981603975 : Int) * 1) * (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 : Int) = (67957636692818622945803302226576024774281617342292144440346726079468119878500971156506507279763402336805663101503265046209148 : Int) * 1 * 67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH1)) = N3.frac (67957636692818622945803302226576024774281617342292144440346726079468119878500971156506507279763402336805663101503265046209148) (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67957636692818622945803302226576024774281617342292144440346726079468119878500971156506507279763402336805663101503265046209148 : Int) * 67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 = (67957636692818622945803302226576024774281617342292144440346726079468119878500971156506507279763402336805663101503265046209148 : Int) * 67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G019082P03LogY ^ 2) * q11EdgeS001G019082P03LogH1)) = q11EdgeS001G019082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 0 5 q11EdgeS001G019082P03LogH1 q11EdgeS001G019082P03LogH0 q11EdgeS001G019082P03LogH1_exact hBridge32
theorem q11EdgeS001G019082P03LogP0_exact : (q11EdgeS001G019082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P03LogP0 := by
  have hBridge1 : q11EdgeS001G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G019082P03LogP1_exact : (q11EdgeS001G019082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P03LogP1 := by
  have hBridge1 : q11EdgeS001G019082P03LogP1 = N3.frac (52636844410777176266025) (3879308585037287274468649) := rfl
  have hBridge2 : q11EdgeS001G019082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt4 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge8 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge10 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52636844410777176266025 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1 * 3879308585037287274468649 := rfl
  have hBridge15 : (q11EdgeS001G019082P03LogP0 * (q11EdgeS001G019082P03LogY ^ 2)) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52636844410777176266025 : Int) * 3879308585037287274468649 = (52636844410777176266025 : Int) * 3879308585037287274468649 := rfl
  have hBridge19 : (q11EdgeS001G019082P03LogP0 * (q11EdgeS001G019082P03LogY ^ 2)) = q11EdgeS001G019082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 0 q11EdgeS001G019082P03LogP0 q11EdgeS001G019082P03LogP1 q11EdgeS001G019082P03LogP0_exact hBridge19
theorem q11EdgeS001G019082P03LogP2_exact : (q11EdgeS001G019082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P03LogP2 := by
  have hBridge1 : q11EdgeS001G019082P03LogP2 = N3.frac (2770637389524364460488409391288972561569300625) (15049035097943999912916353098940630363565283885201) := rfl
  have hBridge2 : q11EdgeS001G019082P03LogP1 = N3.frac (52636844410777176266025) (3879308585037287274468649) := rfl
  have hBridge3 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt4 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge8 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge10 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge9.trans hBridge8
  have hInt11 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15049035097943999912916353098940630363565283885201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52636844410777176266025 : Int) * (52636844410777176266025 : Int) * (15049035097943999912916353098940630363565283885201 : Int) = (2770637389524364460488409391288972561569300625 : Int) * 3879308585037287274468649 * 3879308585037287274468649 := rfl
  have hBridge15 : (q11EdgeS001G019082P03LogP1 * (q11EdgeS001G019082P03LogY ^ 2)) = N3.frac (2770637389524364460488409391288972561569300625) (15049035097943999912916353098940630363565283885201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15049035097943999912916353098940630363565283885201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15049035097943999912916353098940630363565283885201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2770637389524364460488409391288972561569300625 : Int) * 15049035097943999912916353098940630363565283885201 = (2770637389524364460488409391288972561569300625 : Int) * 15049035097943999912916353098940630363565283885201 := rfl
  have hBridge19 : (q11EdgeS001G019082P03LogP1 * (q11EdgeS001G019082P03LogY ^ 2)) = q11EdgeS001G019082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 1 q11EdgeS001G019082P03LogP1 q11EdgeS001G019082P03LogP2 q11EdgeS001G019082P03LogP1_exact hBridge19
theorem q11EdgeS001G019082P03LogP3_exact : (q11EdgeS001G019082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P03LogP3 := by
  have hBridge1 : q11EdgeS001G019082P03LogP3 = N3.frac (145837609191075809631761796759824053730595929287799864724008198765625) (58379851051981612213601030974636987586959761341386799586954780959589563449) := rfl
  have hBridge2 : q11EdgeS001G019082P03LogP2 = N3.frac (2770637389524364460488409391288972561569300625) (15049035097943999912916353098940630363565283885201) := rfl
  have hBridge3 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt4 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge8 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge10 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge9.trans hBridge8
  have hInt11 : (15049035097943999912916353098940630363565283885201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58379851051981612213601030974636987586959761341386799586954780959589563449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2770637389524364460488409391288972561569300625 : Int) * (52636844410777176266025 : Int) * (58379851051981612213601030974636987586959761341386799586954780959589563449 : Int) = (145837609191075809631761796759824053730595929287799864724008198765625 : Int) * 15049035097943999912916353098940630363565283885201 * 3879308585037287274468649 := rfl
  have hBridge15 : (q11EdgeS001G019082P03LogP2 * (q11EdgeS001G019082P03LogY ^ 2)) = N3.frac (145837609191075809631761796759824053730595929287799864724008198765625) (58379851051981612213601030974636987586959761341386799586954780959589563449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58379851051981612213601030974636987586959761341386799586954780959589563449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58379851051981612213601030974636987586959761341386799586954780959589563449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145837609191075809631761796759824053730595929287799864724008198765625 : Int) * 58379851051981612213601030974636987586959761341386799586954780959589563449 = (145837609191075809631761796759824053730595929287799864724008198765625 : Int) * 58379851051981612213601030974636987586959761341386799586954780959589563449 := rfl
  have hBridge19 : (q11EdgeS001G019082P03LogP2 * (q11EdgeS001G019082P03LogY ^ 2)) = q11EdgeS001G019082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 2 q11EdgeS001G019082P03LogP2 q11EdgeS001G019082P03LogP3 q11EdgeS001G019082P03LogP2_exact hBridge19
theorem q11EdgeS001G019082P03LogP4_exact : (q11EdgeS001G019082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P03LogP4 := by
  have hBridge1 : q11EdgeS001G019082P03LogP4 = N3.frac (7676431544230384880658958608711217218640902988315607106318624386444261990494404451625390625) (226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401) := rfl
  have hBridge2 : q11EdgeS001G019082P03LogP3 = N3.frac (145837609191075809631761796759824053730595929287799864724008198765625) (58379851051981612213601030974636987586959761341386799586954780959589563449) := rfl
  have hBridge3 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt4 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge8 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge10 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge9.trans hBridge8
  have hInt11 : (58379851051981612213601030974636987586959761341386799586954780959589563449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145837609191075809631761796759824053730595929287799864724008198765625 : Int) * (52636844410777176266025 : Int) * (226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401 : Int) = (7676431544230384880658958608711217218640902988315607106318624386444261990494404451625390625 : Int) * 58379851051981612213601030974636987586959761341386799586954780959589563449 * 3879308585037287274468649 := rfl
  have hBridge15 : (q11EdgeS001G019082P03LogP3 * (q11EdgeS001G019082P03LogY ^ 2)) = N3.frac (7676431544230384880658958608711217218640902988315607106318624386444261990494404451625390625) (226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7676431544230384880658958608711217218640902988315607106318624386444261990494404451625390625 : Int) * 226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401 = (7676431544230384880658958608711217218640902988315607106318624386444261990494404451625390625 : Int) * 226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401 := rfl
  have hBridge19 : (q11EdgeS001G019082P03LogP3 * (q11EdgeS001G019082P03LogY ^ 2)) = q11EdgeS001G019082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 3 q11EdgeS001G019082P03LogP3 q11EdgeS001G019082P03LogP4 q11EdgeS001G019082P03LogP3_exact hBridge19
theorem q11EdgeS001G019082P03LogP5_exact : (q11EdgeS001G019082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P03LogP5 := by
  have hBridge1 : q11EdgeS001G019082P03LogP5 = N3.frac (404063132823636742561603517713261556052297375093388682239777147449617995215502124256376333228968015078019541015625) (878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249) := rfl
  have hBridge2 : q11EdgeS001G019082P03LogP4 = N3.frac (7676431544230384880658958608711217218640902988315607106318624386444261990494404451625390625) (226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401) := rfl
  have hBridge3 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt4 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge8 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge10 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge9.trans hBridge8
  have hInt11 : (226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7676431544230384880658958608711217218640902988315607106318624386444261990494404451625390625 : Int) * (52636844410777176266025 : Int) * (878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249 : Int) = (404063132823636742561603517713261556052297375093388682239777147449617995215502124256376333228968015078019541015625 : Int) * 226473457379150375051977418657990601955557122193115144487100138112391783546984879786793937346810401 * 3879308585037287274468649 := rfl
  have hBridge15 : (q11EdgeS001G019082P03LogP4 * (q11EdgeS001G019082P03LogY ^ 2)) = N3.frac (404063132823636742561603517713261556052297375093388682239777147449617995215502124256376333228968015078019541015625) (878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (404063132823636742561603517713261556052297375093388682239777147449617995215502124256376333228968015078019541015625 : Int) * 878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249 = (404063132823636742561603517713261556052297375093388682239777147449617995215502124256376333228968015078019541015625 : Int) * 878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249 := rfl
  have hBridge19 : (q11EdgeS001G019082P03LogP4 * (q11EdgeS001G019082P03LogY ^ 2)) = q11EdgeS001G019082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 4 q11EdgeS001G019082P03LogP4 q11EdgeS001G019082P03LogP5 q11EdgeS001G019082P03LogP4_exact hBridge19
theorem q11EdgeS001G019082P03LogP6_exact : (q11EdgeS001G019082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P03LogP6 := by
  have hBridge1 : q11EdgeS001G019082P03LogP6 = N3.frac (21268608254568959465380586820426648734992168318599015000308068675106275965277529699841598258704528452984319084701557629844757773681640625) (3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601) := rfl
  have hBridge2 : q11EdgeS001G019082P03LogP5 = N3.frac (404063132823636742561603517713261556052297375093388682239777147449617995215502124256376333228968015078019541015625) (878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249) := rfl
  have hBridge3 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hInt4 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge8 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge10 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge9.trans hBridge8
  have hInt11 : (878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (404063132823636742561603517713261556052297375093388682239777147449617995215502124256376333228968015078019541015625 : Int) * (52636844410777176266025 : Int) * (3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601 : Int) = (21268608254568959465380586820426648734992168318599015000308068675106275965277529699841598258704528452984319084701557629844757773681640625 : Int) * 878560427494014227910266082675129411384557905722836039756059042598808452461249782876802104829411875017183129391782221618249 * 3879308585037287274468649 := rfl
  have hBridge15 : (q11EdgeS001G019082P03LogP5 * (q11EdgeS001G019082P03LogY ^ 2)) = N3.frac (21268608254568959465380586820426648734992168318599015000308068675106275965277529699841598258704528452984319084701557629844757773681640625) (3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21268608254568959465380586820426648734992168318599015000308068675106275965277529699841598258704528452984319084701557629844757773681640625 : Int) * 3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601 = (21268608254568959465380586820426648734992168318599015000308068675106275965277529699841598258704528452984319084701557629844757773681640625 : Int) * 3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601 := rfl
  have hBridge19 : (q11EdgeS001G019082P03LogP5 * (q11EdgeS001G019082P03LogY ^ 2)) = q11EdgeS001G019082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03LogY ^ 2) 5 q11EdgeS001G019082P03LogP5 q11EdgeS001G019082P03LogP6 q11EdgeS001G019082P03LogP5_exact hBridge19
def q11EdgeS001G019082P03LogPositive : QI := ⟨((316731700851 : Rat) / 274877906944), ((1266926803409 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082P03LogPositive_exact : logPos q11EdgeS001G019082P03LogArgument q11EdgeS001G019082P03LogK = q11EdgeS001G019082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G019082P03LogArgument q11EdgeS001G019082P03LogK q11EdgeS001G019082P03LogDown q11EdgeS001G019082P03LogUp q11EdgeS001G019082P03LogY q11EdgeS001G019082P03LogH0 q11EdgeS001G019082P03LogP6 q11EdgeS001G019082P03LogPositive
    q11EdgeS001G019082P03LogDown_exact q11EdgeS001G019082P03LogUp_exact q11EdgeS001G019082P03LogY_exact q11EdgeS001G019082P03LogH0_exact q11EdgeS001G019082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P03LogDown = N3.frac (870084418381) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082P03LogUp = N3.frac (435042209191) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G019082P03LogY = N3.frac (-229427209395) (1969596046157) := rfl
  have hBridge7 : q11EdgeS001G019082P03LogH0 = N3.frac (67957636692818622945803302226576024774281617342292144440346726079468119878500971156506507279763402336805663101503265046209148) (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173) := rfl
  have hBridge8 : q11EdgeS001G019082P03LogP6 = N3.frac (21268608254568959465380586820426648734992168318599015000308068675106275965277529699841598258704528452984319084701557629844757773681640625) (3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870084418381 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870084418380 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G019082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1969596046157 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969596046156 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-229427209395 : Int) * 1 < (0 : Int) * 1969596046157 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229427209394 rfl
  have hBridge16 : q11EdgeS001G019082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G019082P03LogY) = N3.frac (229427209395) (1969596046157) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-229427209395) (1969596046157))
  have hInt18 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-229427209395 : Int) * (67957636692818622945803302226576024774281617342292144440346726079468119878500971156506507279763402336805663101503265046209148 : Int) * (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 : Int) = (-15591330943512633499342365956419127369775816232689323211779013410636839749591804268234673762354369953983945183810414729032810549160545460 : Int) * 1969596046157 * 67649152917039095549090488365984964676610958740658375061216546280108250839516233281513762071864714376323100963167231064605173 := rfl
  have hBridge22 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0) = N3.frac (-15591330943512633499342365956419127369775816232689323211779013410636839749591804268234673762354369953983945183810414729032810549160545460) (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15591330943512633499342365956419127369775816232689323211779013410636839749591804268234673762354369953983945183810414729032810549160545460 : Int) * (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 : Int) = (-31182661887025266998684731912838254739551632465378646423558026821273679499183608536469347524708739907967890367620829458065621098321090920 : Int) * 1 * 133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) = N3.frac (-31182661887025266998684731912838254739551632465378646423558026821273679499183608536469347524708739907967890367620829458065621098321090920) (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6712791049118605229761632861101374213573929286149698831834635623439017878320716166584378397470379854619883682423274178580722540126674095485177877864935167415357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229427209395 : Int) * (21268608254568959465380586820426648734992168318599015000308068675106275965277529699841598258704528452984319084701557629844757773681640625 : Int) * (6712791049118605229761632861101374213573929286149698831834635623439017878320716166584378397470379854619883682423274178580722540126674095485177877864935167415357 : Int) = (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875 : Int) * 1969596046157 * 3408207008851558554241704731816580104303644712827589933088596383150998794280687419638691980084887525077086969835525108642782631819802720242396775601 := rfl
  have hBridge32 : ((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) = N3.frac (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875) (6712791049118605229761632861101374213573929286149698831834635623439017878320716166584378397470379854619883682423274178580722540126674095485177877864935167415357) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1969596046157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-229427209395 : Int) * (-229427209395 : Int) * (3879308585037287274468649 : Int) = (52636844410777176266025 : Int) * 1969596046157 * 1969596046157 := rfl
  have hBridge37 : (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) = N3.frac (52636844410777176266025) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G019082P03LogY ^ 2) = (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogY) := pow_two q11EdgeS001G019082P03LogY
  have hBridge39 : (q11EdgeS001G019082P03LogY ^ 2) = N3.frac (52636844410777176266025) (3879308585037287274468649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3879308585037287274468649 - (52636844410777176266025 : Int) * 1) * (3879308585037287274468649 : Int) = (3826671740626510098202624 : Int) * 1 * 3879308585037287274468649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2)) = N3.frac (3826671740626510098202624) (3879308585037287274468649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6712791049118605229761632861101374213573929286149698831834635623439017878320716166584378397470379854619883682423274178580722540126674095485177877864935167415357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3879308585037287274468649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6621707772222983515292577698949187572425766157056266755140513593155439422533800996526452281869763120853231279509596728408621569532087743020339930147717782700032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3826671740626510098202624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875 : Int) * 3879308585037287274468649 * (6621707772222983515292577698949187572425766157056266755140513593155439422533800996526452281869763120853231279509596728408621569532087743020339930147717782700032 : Int) = (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875 : Int) * 6712791049118605229761632861101374213573929286149698831834635623439017878320716166584378397470379854619883682423274178580722540126674095485177877864935167415357 * (3826671740626510098202624 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))) = N3.frac (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875) (6621707772222983515292577698949187572425766157056266755140513593155439422533800996526452281869763120853231279509596728408621569532087743020339930147717782700032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6621707772222983515292577698949187572425766157056266755140513593155439422533800996526452281869763120853231279509596728408621569532087743020339930147717782700032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875 : Int) * (3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016 : Int) = (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875 : Int) * 1 * 6621707772222983515292577698949187572425766157056266755140513593155439422533800996526452281869763120853231279509596728408621569532087743020339930147717782700032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2)))) = N3.frac (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875) (3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G019082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G019082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G019082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G019082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((435042209191 : Int) * 1099511627776 - (870084418381 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G019082P03LogUp - q11EdgeS001G019082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870084418381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870084418381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870084418381 : Int) = (1 : Int) * 1099511627776 * (870084418381 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G019082P03LogUp - q11EdgeS001G019082P03LogDown) / q11EdgeS001G019082P03LogDown) = N3.frac (1) (870084418381) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-31182661887025266998684731912838254739551632465378646423558026821273679499183608536469347524708739907967890367620829458065621098321090920 : Int) * 3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016 - (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875 : Int) * 133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161) * (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) = (-59662905520671186228286664505088816496688391044328904789354174620001560690506782336690799077822266381689318900391401202983241078741660183210436165939065496021415 : Int) * 133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 * 3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) = N3.frac (-59662905520671186228286664505088816496688391044328904789354174620001560690506782336690799077822266381689318900391401202983241078741660183210436165939065496021415) (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G019082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-59662905520671186228286664505088816496688391044328904789354174620001560690506782336690799077822266381689318900391401202983241078741660183210436165939065496021415 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232) * (121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 : Int) = (140072386782437851934886368243514699080638620699792094362650691277442298054397409713087067123843447443961722529584489248467470043441826454486549986252269098062186462225646625069 : Int) * 254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) + ((q11EdgeS001G019082P03LogK : Rat) * L2.lo)) = N3.frac (140072386782437851934886368243514699080638620699792094362650691277442298054397409713087067123843447443961722529584489248467470043441826454486549986252269098062186462225646625069) (121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-31182661887025266998684731912838254739551632465378646423558026821273679499183608536469347524708739907967890367620829458065621098321090920 : Int) * 3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016 + (4879597439561218128731139145818002002561160064516301287516425261431647799764383555733889862031271230817568787297319003425053143085511783739013671875 : Int) * 133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161) * (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) = (-59662905519919728222594236913264221068232418735934486139418664221724031200246308575527084010239247342936503130845495609739453952214201999175267351243257390552665 : Int) * 133241504111270485628879962783060193995962252470097795479640482387688217071464349005887159296527169927808095832595696792831974569088970161 * 3310853886111491757646288849474593786212883078528133377570256796577719711266900498263226140934881560426615639754798364204310784766043871510169965073858891350016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) = N3.frac (-59662905519919728222594236913264221068232418735934486139418664221724031200246308575527084010239247342936503130845495609739453952214201999175267351243257390552665) (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870084418381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-59662905519919728222594236913264221068232418735934486139418664221724031200246308575527084010239247342936503130845495609739453952214201999175267351243257390552665 : Int) * 870084418381 + (1 : Int) * 254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232) * (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) = (-59662905519626727056448825697501749422401793109816304543048966813976573917331602714219442014048417027086300731503225938026157359054242745160628851733080184968793 : Int) * 254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 * 870084418381 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) + ((q11EdgeS001G019082P03LogUp - q11EdgeS001G019082P03LogDown) / q11EdgeS001G019082P03LogDown)) = N3.frac (-59662905519626727056448825697501749422401793109816304543048966813976573917331602714219442014048417027086300731503225938026157359054242745160628851733080184968793) (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G019082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-59662905519626727056448825697501749422401793109816304543048966813976573917331602714219442014048417027086300731503225938026157359054242745160628851733080184968793 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232) * (121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 : Int) = (140072386782935888878487838383041179185544763133593596442319686085695738583896940109140536733728163492839226398923548613388459331871876534851383424677312236215829199910551805651 : Int) * 254935749230584865338764241409543721538391997046666270072909773336484417767551338366268412851985880152849404261119474043731930426985378106283087310687134633951232 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) + ((q11EdgeS001G019082P03LogUp - q11EdgeS001G019082P03LogDown) / q11EdgeS001G019082P03LogDown)) + ((q11EdgeS001G019082P03LogK : Rat) * L2.hi)) = N3.frac (140072386782935888878487838383041179185544763133593596442319686085695738583896940109140536733728163492839226398923548613388459331871876534851383424677312236215829199910551805651) (121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1266926803404 : Int) * 121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 ≤ (140072386782437851934886368243514699080638620699792094362650691277442298054397409713087067123843447443961722529584489248467470043441826454486549986252269098062186462225646625069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24943735916226511712312134695228162776000939605072147234418246619807713030900460032410553697821716927927713265267310355699320245859514736715945730785916291351456543776958316544 rfl
  have hInt115 : (140072386782437851934886368243514699080638620699792094362650691277442298054397409713087067123843447443961722529584489248467470043441826454486549986252269098062186462225646625069 : Int) * 1099511627776 < ((1266926803404 : Int)+1) * 121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96619102271270086216099464182461066015422856594090464761712588596945492157636822132291104957338176180845234170645524786308474337930967835020908493746752124648543456223041683455 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) + ((q11EdgeS001G019082P03LogK : Rat) * L2.lo))) = N3.frac (1266926803404) 1099511627776 := root129_rdn_cert (1266926803404 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1266926803409 : Int)-1) * 121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 < (140072386782935888878487838383041179185544763133593596442319686085695738583896940109140536733728163492839226398923548613388459331871876534851383424677312236215829199910551805651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86289793718076460936083717185503158700301630099127416150328301895234904669091668470495761682037601497563503102589695937652469285835214279602775426986220323242529429707005362175 rfl
  have hInt119 : (140072386782935888878487838383041179185544763133593596442319686085695738583896940109140536733728163492839226398923548613388459331871876534851383424677312236215829199910551805651 : Int) * 1099511627776 ≤ (1266926803409 : Int) * 121562838187496597928411598877689228791423796199162611996130835216753205188537282164701658655159893108772947435912835142007794583790482571736854224532668416000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35273044469420136992327881692186070091122166100035195845802533321518300519445613694205896973122291611209444333323139204355325297955268292134078797546448092757470570292994637824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) + ((q11EdgeS001G019082P03LogUp - q11EdgeS001G019082P03LogDown) / q11EdgeS001G019082P03LogDown)) + ((q11EdgeS001G019082P03LogK : Rat) * L2.hi))) = N3.frac (1266926803409) 1099511627776 := root129_rup_cert (1266926803409 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G019082P03LogPositive.lo = N3.frac (316731700851) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G019082P03LogPositive.hi = N3.frac (1266926803409) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1266926803404 : Int) * 274877906944 = (316731700851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) + ((q11EdgeS001G019082P03LogK : Rat) * L2.lo))) = q11EdgeS001G019082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1266926803409 : Int) * 1099511627776 = (1266926803409 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G019082P03LogY * q11EdgeS001G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G019082P03LogY) * q11EdgeS001G019082P03LogP6) / ((1 : Rat) - (q11EdgeS001G019082P03LogY ^ 2))))) + ((q11EdgeS001G019082P03LogUp - q11EdgeS001G019082P03LogDown) / q11EdgeS001G019082P03LogDown)) + ((q11EdgeS001G019082P03LogK : Rat) * L2.hi))) = q11EdgeS001G019082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G019082P03LogValue : QI := ⟨((316731700851 : Rat) / 274877906944), ((1266926803409 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G019082P03LogValue_exact : logI q11EdgeS001G019082P03LogArgument = q11EdgeS001G019082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G019082P03LogArgument q11EdgeS001G019082P03LogK q11EdgeS001G019082P03LogPositive q11EdgeS001G019082P03LogValue q11EdgeS001G019082P03LogK_exact q11EdgeS001G019082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P03LogArgument = N3.frac (19400423096098935941370599449369152647521) (6129000338155875257531666940854626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6129000338155875257531666940854626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6129000338155875257531666940854626562499 rfl
  have hInt7 : (0 : Int) * 6129000338155875257531666940854626562500 < (19400423096098935941370599449369152647521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19400423096098935941370599449369152647520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G019082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P03LogPositive.lo = N3.frac (316731700851) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G019082P03LogPositive.hi = N3.frac (1266926803409) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G019082P03LogValue.lo = N3.frac (316731700851) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G019082P03LogValue.hi = N3.frac (1266926803409) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (316731700851 : Int) * 274877906944 = (316731700851 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G019082P03LogPositive.lo = q11EdgeS001G019082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1266926803409 : Int) * 1099511627776 = (1266926803409 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G019082P03LogPositive.hi = q11EdgeS001G019082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G019082P03AtanMagnitude : Rat := ((139045569909030261711 : Rat) / 8170225503125000000)
def q11EdgeS001G019082P03AtanReduced : Rat := ((8170225503125000000 : Rat) / 139045569909030261711)
def q11EdgeS001G019082P03AtanRatio : Rat := ((8170225503125000000 : Rat) / 139045569909030261711)
def q11EdgeS001G019082P03AtanDown : Rat := ((64606574291 : Rat) / 1099511627776)
def q11EdgeS001G019082P03AtanUp : Rat := ((16151643573 : Rat) / 274877906944)
def q11EdgeS001G019082P03AtanIndex : Nat := 0
theorem q11EdgeS001G019082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G019082P03AtanArgument = q11EdgeS001G019082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G019082P03AtanArgument = N3.frac (139045569909030261711) (8170225503125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8170225503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8170225503124999999 rfl
  have hInt5 : (0 : Int) * 8170225503125000000 ≤ (139045569909030261711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139045569909030261711 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G019082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G019082P03AtanMagnitude = N3.frac (139045569909030261711) (8170225503125000000) := rfl
  have hInt8 : (8170225503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8170225503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139045569909030261711 : Int) * 8170225503125000000 = (139045569909030261711 : Int) * 8170225503125000000 := rfl
  have hBridge11 : q11EdgeS001G019082P03AtanArgument = q11EdgeS001G019082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G019082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G019082P03AtanMagnitude = q11EdgeS001G019082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G019082P03AtanMagnitude = N3.frac (139045569909030261711) (8170225503125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (8170225503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8170225503124999999 rfl
  have hInt5 : (1 : Int) * 8170225503125000000 < (139045569909030261711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130875344405905261710 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (8170225503125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 8170225503125000000 * (139045569909030261711 : Int) = (8170225503125000000 : Int) * 1 * (139045569909030261711 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G019082P03AtanMagnitude) = N3.frac (8170225503125000000) (139045569909030261711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G019082P03AtanReduced = N3.frac (8170225503125000000) (139045569909030261711) := rfl
  have hInt14 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (8170225503125000000 : Int) * 139045569909030261711 = (8170225503125000000 : Int) * 139045569909030261711 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G019082P03AtanMagnitude) = q11EdgeS001G019082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G019082P03AtanIndex_exact : atIdx q11EdgeS001G019082P03AtanReduced = q11EdgeS001G019082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G019082P03AtanReduced = N3.frac (8170225503125000000) (139045569909030261711) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139045569909030261711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139045569909030261710 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (8170225503125000000 : Int) * 8 < (1 : Int) * 139045569909030261711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73683765884030261710 rfl
  have hBridge13 : q11EdgeS001G019082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G019082P03AtanIndex]
theorem q11EdgeS001G019082P03AtanRatio_exact : (q11EdgeS001G019082P03AtanReduced - (q11EdgeS001G019082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G019082P03AtanReduced * ((q11EdgeS001G019082P03AtanIndex : Rat) / 4)) = q11EdgeS001G019082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G019082P03AtanReduced = N3.frac (8170225503125000000) (139045569909030261711) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G019082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G019082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G019082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G019082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((8170225503125000000 : Int) * 1 - (0 : Int) * 139045569909030261711) * (139045569909030261711 : Int) = (8170225503125000000 : Int) * 139045569909030261711 * 1 := rfl
  have hBridge16 : (q11EdgeS001G019082P03AtanReduced - ((q11EdgeS001G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (8170225503125000000) (139045569909030261711) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8170225503125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139045569909030261711 * 1 := rfl
  have hBridge22 : (q11EdgeS001G019082P03AtanReduced * ((q11EdgeS001G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G019082P03AtanReduced * ((q11EdgeS001G019082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (8170225503125000000 : Int) * 1 * (139045569909030261711 : Int) = (8170225503125000000 : Int) * 139045569909030261711 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P03AtanReduced - ((q11EdgeS001G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P03AtanReduced * ((q11EdgeS001G019082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (8170225503125000000) (139045569909030261711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G019082P03AtanRatio = N3.frac (8170225503125000000) (139045569909030261711) := rfl
  have hInt35 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139045569909030261711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (8170225503125000000 : Int) * 139045569909030261711 = (8170225503125000000 : Int) * 139045569909030261711 := rfl
  have hBridge38 : ((q11EdgeS001G019082P03AtanReduced - ((q11EdgeS001G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G019082P03AtanReduced * ((q11EdgeS001G019082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G019082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G019082P03AtanDown_exact : rdn q11EdgeS001G019082P03AtanRatio = q11EdgeS001G019082P03AtanDown := by
  have hBridge1 : q11EdgeS001G019082P03AtanRatio = N3.frac (8170225503125000000) (139045569909030261711) := rfl
  have hInt2 : 0 < (139045569909030261711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (64606574291 : Int) * 139045569909030261711 ≤ (8170225503125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75759609801105728099 rfl
  have hInt4 : (8170225503125000000 : Int) * 1099511627776 < ((64606574291 : Int)+1) * 139045569909030261711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63285960107924533611 rfl
  have hBridge5 : (rdn q11EdgeS001G019082P03AtanRatio) = N3.frac (64606574291) 1099511627776 := root129_rdn_cert (64606574291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64606574291 : Int) * 1099511627776 = (64606574291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G019082P03AtanRatio) = q11EdgeS001G019082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G019082P03AtanUp_exact : rup q11EdgeS001G019082P03AtanRatio = q11EdgeS001G019082P03AtanUp := by
  have hBridge1 : q11EdgeS001G019082P03AtanRatio = N3.frac (8170225503125000000) (139045569909030261711) := rfl
  have hInt2 : 0 < (139045569909030261711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((64606574292 : Int)-1) * 139045569909030261711 < (8170225503125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75759609801105728098 rfl
  have hInt4 : (8170225503125000000 : Int) * 1099511627776 ≤ (64606574292 : Int) * 139045569909030261711 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63285960107924533612 rfl
  have hBridge5 : (rup q11EdgeS001G019082P03AtanRatio) = N3.frac (64606574292) 1099511627776 := root129_rup_cert (64606574292 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G019082P03AtanUp = N3.frac (16151643573) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (64606574292 : Int) * 274877906944 = (16151643573 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G019082P03AtanRatio) = q11EdgeS001G019082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G019082P03AtanH0 : Rat := ((1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619 : Rat) / (495 * 2 ^ 400))
def q11EdgeS001G019082P03AtanH1 : Rat := ((351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221 : Rat) / (495 * 2 ^ 320))
def q11EdgeS001G019082P03AtanH2 : Rat := ((174487634682097256297435372454742684223755911985637746816707105776318733499 : Rat) / (495 * 2 ^ 240))
def q11EdgeS001G019082P03AtanH3 : Rat := ((144301212484645803962205351398559630480434301828655 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G019082P03AtanH4 : Rat := ((13260617930786354402393807 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G019082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G019082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G019082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G019082P03AtanP1 : Rat := ((4174009441618502152681 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G019082P03AtanP2 : Rat := ((17422354818720400130521179835513031035487761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G019082P03AtanP3 : Rat := ((72721073508566557644243797882467241719380659641427943683328837241 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G019082P03AtanP4 : Rat := ((303538447429389946494265989064644740468613004447029221361731841688372514286563180793121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G019082P03AtanP5 : Rat := ((1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G019082P03AtanP6 : Rat := ((5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G019082P03AtanH6_exact : hsum (-q11EdgeS001G019082P03AtanDown ^ 2) 6 0 = q11EdgeS001G019082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge8 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (-4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G019082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G019082P03AtanH5_exact : hsum (-q11EdgeS001G019082P03AtanDown ^ 2) 5 1 = q11EdgeS001G019082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge8 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (-4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4174009441618502152681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH6)) = q11EdgeS001G019082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P03AtanDown ^ 2) 5 0 q11EdgeS001G019082P03AtanH6 q11EdgeS001G019082P03AtanH5 q11EdgeS001G019082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a987d51f8a4036a2 : q11EdgeS001G019082P03AtanH4 = N3.frac (13260617930786354402393807) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanH4_exact : hsum (-q11EdgeS001G019082P03AtanDown ^ 2) 4 2 = q11EdgeS001G019082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge8 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (-4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P03AtanH4 = N3.frac (13260617930786354402393807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a987d51f8a4036a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4174009441618502152681 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4174009441618502152681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH5) = N3.frac (-4174009441618502152681) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4174009441618502152681 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13260617930786354402393807 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH5)) = N3.frac (13260617930786354402393807) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13260617930786354402393807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13260617930786354402393807 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH5)) = q11EdgeS001G019082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P03AtanDown ^ 2) 4 1 q11EdgeS001G019082P03AtanH5 q11EdgeS001G019082P03AtanH4 q11EdgeS001G019082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6c19540490de55c0 : q11EdgeS001G019082P03AtanH3 = N3.frac (144301212484645803962205351398559630480434301828655) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanH3_exact : hsum (-q11EdgeS001G019082P03AtanDown ^ 2) 3 3 = q11EdgeS001G019082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge8 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (-4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P03AtanH3 = N3.frac (144301212484645803962205351398559630480434301828655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c19540490de55c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P03AtanH4 = N3.frac (13260617930786354402393807) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a987d51f8a4036a2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4174009441618502152681 : Int) * (13260617930786354402393807 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-55349944444797848565635291478912637929002846567 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH4) = N3.frac (-55349944444797848565635291478912637929002846567) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-55349944444797848565635291478912637929002846567 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144301212484645803962205351398559630480434301828655 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH4)) = N3.frac (144301212484645803962205351398559630480434301828655) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144301212484645803962205351398559630480434301828655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144301212484645803962205351398559630480434301828655 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH4)) = q11EdgeS001G019082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P03AtanDown ^ 2) 3 2 q11EdgeS001G019082P03AtanH4 q11EdgeS001G019082P03AtanH3 q11EdgeS001G019082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_549d517ebb2a5a97 : q11EdgeS001G019082P03AtanH2 = N3.frac (174487634682097256297435372454742684223755911985637746816707105776318733499) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanH2_exact : hsum (-q11EdgeS001G019082P03AtanDown ^ 2) 2 4 = q11EdgeS001G019082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge8 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (-4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P03AtanH2 = N3.frac (174487634682097256297435372454742684223755911985637746816707105776318733499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_549d517ebb2a5a97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P03AtanH3 = N3.frac (144301212484645803962205351398559630480434301828655) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6c19540490de55c0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4174009441618502152681 : Int) * (144301212484645803962205351398559630480434301828655 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-86044946192558466262216023761249768632998761009706007466381630330124865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH3) = N3.frac (-86044946192558466262216023761249768632998761009706007466381630330124865) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-86044946192558466262216023761249768632998761009706007466381630330124865 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174487634682097256297435372454742684223755911985637746816707105776318733499 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH3)) = N3.frac (174487634682097256297435372454742684223755911985637746816707105776318733499) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174487634682097256297435372454742684223755911985637746816707105776318733499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174487634682097256297435372454742684223755911985637746816707105776318733499 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH3)) = q11EdgeS001G019082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P03AtanDown ^ 2) 2 3 q11EdgeS001G019082P03AtanH3 q11EdgeS001G019082P03AtanH2 q11EdgeS001G019082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d5e4199fc048e031 : q11EdgeS001G019082P03AtanH1 = N3.frac (351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanH1_exact : hsum (-q11EdgeS001G019082P03AtanDown ^ 2) 1 5 = q11EdgeS001G019082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge8 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (-4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P03AtanH1 = N3.frac (351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5e4199fc048e031
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P03AtanH2 = N3.frac (174487634682097256297435372454742684223755911985637746816707105776318733499) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_549d517ebb2a5a97
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4174009441618502152681 : Int) * (174487634682097256297435372454742684223755911985637746816707105776318733499 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-728313034608753959132785016825214870658372294547946260661120471602923827908511270399719047360819 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH2) = N3.frac (-728313034608753959132785016825214870658372294547946260661120471602923827908511270399719047360819) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-728313034608753959132785016825214870658372294547946260661120471602923827908511270399719047360819 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH2)) = N3.frac (351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH2)) = q11EdgeS001G019082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P03AtanDown ^ 2) 1 4 q11EdgeS001G019082P03AtanH2 q11EdgeS001G019082P03AtanH1 q11EdgeS001G019082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a492f3cedb9eba95 : q11EdgeS001G019082P03AtanH0 = N3.frac (1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanH0_exact : hsum (-q11EdgeS001G019082P03AtanDown ^ 2) 0 6 = q11EdgeS001G019082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge8 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (-4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G019082P03AtanH0 = N3.frac (1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a492f3cedb9eba95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G019082P03AtanH1 = N3.frac (351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d5e4199fc048e031
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-4174009441618502152681 : Int) * (351709547892341409636045796501150884038787873894299760780600744819063330925897179483389025297174221 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-1468038973610007807905977956797460919212059875503101141087812603224307077676584726582674980667935368703493082434799236501 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH1) = N3.frac (-1468038973610007807905977956797460919212059875503101141087812603224307077676584726582674980667935368703493082434799236501) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-1468038973610007807905977956797460919212059875503101141087812603224307077676584726582674980667935368703493082434799236501 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH1)) = N3.frac (1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G019082P03AtanDown ^ 2)) * q11EdgeS001G019082P03AtanH1)) = q11EdgeS001G019082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G019082P03AtanDown ^ 2) 0 5 q11EdgeS001G019082P03AtanH1 q11EdgeS001G019082P03AtanH0 q11EdgeS001G019082P03AtanH1_exact hBridge33
theorem q11EdgeS001G019082P03AtanP0_exact : (q11EdgeS001G019082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G019082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G019082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7d67bb3673f0530d : q11EdgeS001G019082P03AtanP1 = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanP1_exact : (q11EdgeS001G019082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G019082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G019082P03AtanP1 = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d67bb3673f0530d
  have hBridge2 : q11EdgeS001G019082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge10 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4174009441618502152681 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P03AtanP0 * (q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4174009441618502152681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4174009441618502152681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P03AtanP0 * (q11EdgeS001G019082P03AtanDown ^ 2)) = q11EdgeS001G019082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03AtanDown ^ 2) 0 q11EdgeS001G019082P03AtanP0 q11EdgeS001G019082P03AtanP1 q11EdgeS001G019082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cb58573fdd4ba8bb : q11EdgeS001G019082P03AtanP2 = N3.frac (17422354818720400130521179835513031035487761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanP2_exact : (q11EdgeS001G019082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G019082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G019082P03AtanP2 = N3.frac (17422354818720400130521179835513031035487761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb58573fdd4ba8bb
  have hBridge2 : q11EdgeS001G019082P03AtanP1 = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7d67bb3673f0530d
  have hBridge3 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge10 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4174009441618502152681 : Int) * (4174009441618502152681 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (17422354818720400130521179835513031035487761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P03AtanP1 * (q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (17422354818720400130521179835513031035487761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17422354818720400130521179835513031035487761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (17422354818720400130521179835513031035487761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P03AtanP1 * (q11EdgeS001G019082P03AtanDown ^ 2)) = q11EdgeS001G019082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03AtanDown ^ 2) 1 q11EdgeS001G019082P03AtanP1 q11EdgeS001G019082P03AtanP2 q11EdgeS001G019082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d09ed149ffc0dc34 : q11EdgeS001G019082P03AtanP3 = N3.frac (72721073508566557644243797882467241719380659641427943683328837241) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanP3_exact : (q11EdgeS001G019082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G019082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G019082P03AtanP3 = N3.frac (72721073508566557644243797882467241719380659641427943683328837241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d09ed149ffc0dc34
  have hBridge2 : q11EdgeS001G019082P03AtanP2 = N3.frac (17422354818720400130521179835513031035487761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cb58573fdd4ba8bb
  have hBridge3 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge10 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17422354818720400130521179835513031035487761 : Int) * (4174009441618502152681 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (72721073508566557644243797882467241719380659641427943683328837241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P03AtanP2 * (q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (72721073508566557644243797882467241719380659641427943683328837241) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (72721073508566557644243797882467241719380659641427943683328837241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (72721073508566557644243797882467241719380659641427943683328837241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P03AtanP2 * (q11EdgeS001G019082P03AtanDown ^ 2)) = q11EdgeS001G019082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03AtanDown ^ 2) 2 q11EdgeS001G019082P03AtanP2 q11EdgeS001G019082P03AtanP3 q11EdgeS001G019082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4b694670f1ee8d8a : q11EdgeS001G019082P03AtanP4 = N3.frac (303538447429389946494265989064644740468613004447029221361731841688372514286563180793121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanP4_exact : (q11EdgeS001G019082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G019082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G019082P03AtanP4 = N3.frac (303538447429389946494265989064644740468613004447029221361731841688372514286563180793121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b694670f1ee8d8a
  have hBridge2 : q11EdgeS001G019082P03AtanP3 = N3.frac (72721073508566557644243797882467241719380659641427943683328837241) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d09ed149ffc0dc34
  have hBridge3 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge10 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (72721073508566557644243797882467241719380659641427943683328837241 : Int) * (4174009441618502152681 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (303538447429389946494265989064644740468613004447029221361731841688372514286563180793121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P03AtanP3 * (q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (303538447429389946494265989064644740468613004447029221361731841688372514286563180793121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (303538447429389946494265989064644740468613004447029221361731841688372514286563180793121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (303538447429389946494265989064644740468613004447029221361731841688372514286563180793121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P03AtanP3 * (q11EdgeS001G019082P03AtanDown ^ 2)) = q11EdgeS001G019082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03AtanDown ^ 2) 3 q11EdgeS001G019082P03AtanP3 q11EdgeS001G019082P03AtanP4 q11EdgeS001G019082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d870e5048e5fb660 : q11EdgeS001G019082P03AtanP5 = N3.frac (1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanP5_exact : (q11EdgeS001G019082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G019082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G019082P03AtanP5 = N3.frac (1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d870e5048e5fb660
  have hBridge2 : q11EdgeS001G019082P03AtanP4 = N3.frac (303538447429389946494265989064644740468613004447029221361731841688372514286563180793121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4b694670f1ee8d8a
  have hBridge3 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge10 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (303538447429389946494265989064644740468613004447029221361731841688372514286563180793121 : Int) * (4174009441618502152681 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P03AtanP4 * (q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P03AtanP4 * (q11EdgeS001G019082P03AtanDown ^ 2)) = q11EdgeS001G019082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03AtanDown ^ 2) 4 q11EdgeS001G019082P03AtanP4 q11EdgeS001G019082P03AtanP5 q11EdgeS001G019082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_76a89cdc71c4709d : q11EdgeS001G019082P03AtanP6 = N3.frac (5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanP6_exact : (q11EdgeS001G019082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G019082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G019082P03AtanP6 = N3.frac (5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76a89cdc71c4709d
  have hBridge2 : q11EdgeS001G019082P03AtanP5 = N3.frac (1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d870e5048e5fb660
  have hBridge3 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (64606574291 : Int) * (64606574291 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4174009441618502152681 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G019082P03AtanDown ^ 2) = (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanDown) := pow_two q11EdgeS001G019082P03AtanDown
  have hBridge10 : (q11EdgeS001G019082P03AtanDown ^ 2) = N3.frac (4174009441618502152681) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1266972345464495000694077323374312829486471822385616654331546182765126668835543193727148676089020931416507401 : Int) * (4174009441618502152681 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G019082P03AtanP5 * (q11EdgeS001G019082P03AtanDown ^ 2)) = N3.frac (5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G019082P03AtanP5 * (q11EdgeS001G019082P03AtanDown ^ 2)) = q11EdgeS001G019082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G019082P03AtanDown ^ 2) 5 q11EdgeS001G019082P03AtanP5 q11EdgeS001G019082P03AtanP6 q11EdgeS001G019082P03AtanP5_exact hBridge19
def q11EdgeS001G019082P03AtanSeries : QI := ⟨((1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Rat) / (6435 * 2 ^ 520)), ((1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G019082P03AtanShifted : QI := ⟨((1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Rat) / (6435 * 2 ^ 520)), ((1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS001G019082P03AtanPositive : QI := ⟨((637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151 : Rat) / (122737884521484375 * 2 ^ 520)), ((637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS001G019082P03AtanValue : QI := ⟨((831288226535 : Rat) / 549755813888), ((103911028317 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_4af6e35e984e864b : q11EdgeS001G019082P03AtanSeries.lo = N3.frac (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_91084f9d24c694ba : q11EdgeS001G019082P03AtanSeries.hi = N3.frac (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanSeries_exact : atser q11EdgeS001G019082P03AtanRatio = q11EdgeS001G019082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G019082P03AtanRatio q11EdgeS001G019082P03AtanDown q11EdgeS001G019082P03AtanUp q11EdgeS001G019082P03AtanH0 q11EdgeS001G019082P03AtanP6 q11EdgeS001G019082P03AtanSeries
    q11EdgeS001G019082P03AtanDown_exact q11EdgeS001G019082P03AtanUp_exact q11EdgeS001G019082P03AtanH0_exact q11EdgeS001G019082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P03AtanDown = N3.frac (64606574291) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G019082P03AtanUp = N3.frac (16151643573) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G019082P03AtanH0 = N3.frac (1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a492f3cedb9eba95
  have hBridge7 : q11EdgeS001G019082P03AtanP6 = N3.frac (5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_76a89cdc71c4709d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (64606574291 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64606574291 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G019082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (64606574291 : Int) * (1276745650679409744071774012184693416873992307574962537710088568884396265820659806615091774893000291192068577044075209984619 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (82486162731330420254402364554373534450328217005104339244108726145819618338425441878715619996407671888785011472764702235262712390830129 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanH0) = N3.frac (82486162731330420254402364554373534450328217005104339244108726145819618338425441878715619996407671888785011472764702235262712390830129) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (64606574291 : Int) * (5288354532238340786251466065332241140798035612194537971699860296584856578407836872670836612892423596092314033091150331137068492081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (341662469964202918525530693757552896860494878806110083013047479805630830118485979410817513219957173451979463873005236243256266037586471689571 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanP6) = N3.frac (341662469964202918525530693757552896860494878806110083013047479805630830118485979410817513219957173451979463873005236243256266037586471689571) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (341662469964202918525530693757552896860494878806110083013047479805630830118485979410817513219957173451979463873005236243256266037586471689571 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (341662469964202918525530693757552896860494878806110083013047479805630830118485979410817513219957173451979463873005236243256266037586471689571 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanP6) / (13 : Rat)) = N3.frac (341662469964202918525530693757552896860494878806110083013047479805630830118485979410817513219957173451979463873005236243256266037586471689571) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((82486162731330420254402364554373534450328217005104339244108726145819618338425441878715619996407671888785011472764702235262712390830129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (341662469964202918525530693757552896860494878806110083013047479805630830118485979410817513219957173451979463873005236243256266037586471689571 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanH0) - ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanP6) / (13 : Rat))) = N3.frac (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((82486162731330420254402364554373534450328217005104339244108726145819618338425441878715619996407671888785011472764702235262712390830129 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (341662469964202918525530693757552896860494878806110083013047479805630830118485979410817513219957173451979463873005236243256266037586471689571 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1296355474528911165191681333773018825875000480147651116899313950083798736931317169977078198919135680767733659793126651097230962490872136118496942714877427634797 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanH0) + ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanP6) / (13 : Rat))) = N3.frac (1296355474528911165191681333773018825875000480147651116899313950083798736931317169977078198919135680767733659793126651097230962490872136118496942714877427634797) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((16151643573 : Int) * 1099511627776 - (64606574291 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G019082P03AtanUp - q11EdgeS001G019082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((1296355474528911165191681333773018825875000480147651116899313950083798736931317169977078198919135680767733659793126651097230962490872136118496942714877427634797 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanH0) + ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P03AtanUp - q11EdgeS001G019082P03AtanDown)) = N3.frac (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G019082P03AtanSeries.lo = N3.frac (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4af6e35e984e864b
  have hBridge52 : q11EdgeS001G019082P03AtanSeries.hi = N3.frac (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91084f9d24c694ba
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanH0) - ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanP6) / (13 : Rat))) = q11EdgeS001G019082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanH0) + ((q11EdgeS001G019082P03AtanDown * q11EdgeS001G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G019082P03AtanUp - q11EdgeS001G019082P03AtanDown)) = q11EdgeS001G019082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26630e6d5687b604 : q11EdgeS001G019082P03AtanShifted.lo = N3.frac (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f5de2bd8ac2caa2e : q11EdgeS001G019082P03AtanShifted.hi = N3.frac (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanShifted_exact : atanS q11EdgeS001G019082P03AtanReduced = q11EdgeS001G019082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G019082P03AtanReduced q11EdgeS001G019082P03AtanRatio q11EdgeS001G019082P03AtanIndex q11EdgeS001G019082P03AtanSeries q11EdgeS001G019082P03AtanShifted
    q11EdgeS001G019082P03AtanIndex_exact q11EdgeS001G019082P03AtanRatio_exact q11EdgeS001G019082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P03AtanSeries.lo = N3.frac (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4af6e35e984e864b
  have hBridge5 : q11EdgeS001G019082P03AtanSeries.hi = N3.frac (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_91084f9d24c694ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G019082P03AtanSeries.lo) = N3.frac (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Int) * 1) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Int) * 1 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G019082P03AtanSeries.hi) = N3.frac (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G019082P03AtanShifted.lo = N3.frac (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26630e6d5687b604
  have hBridge17 : q11EdgeS001G019082P03AtanShifted.hi = N3.frac (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5de2bd8ac2caa2e
  have hInt18 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G019082P03AtanSeries.lo) = q11EdgeS001G019082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G019082P03AtanSeries.hi) = q11EdgeS001G019082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G019082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_53bf71cab45abb76 : q11EdgeS001G019082P03AtanPositive.lo = N3.frac (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_85cf1a6a7bf5caad : q11EdgeS001G019082P03AtanPositive.hi = N3.frac (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G019082P03AtanPositive_exact : atanP q11EdgeS001G019082P03AtanMagnitude = q11EdgeS001G019082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G019082P03AtanMagnitude q11EdgeS001G019082P03AtanReduced q11EdgeS001G019082P03AtanShifted q11EdgeS001G019082P03AtanPositive
    q11EdgeS001G019082P03AtanReduced_exact q11EdgeS001G019082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P03AtanMagnitude = N3.frac (139045569909030261711) (8170225503125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8170225503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8170225503124999999 rfl
  have hInt7 : (1 : Int) * 8170225503125000000 < (139045569909030261711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 130875344405905261710 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G019082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G019082P03AtanShifted.lo = N3.frac (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26630e6d5687b604
  have hBridge24 : q11EdgeS001G019082P03AtanShifted.hi = N3.frac (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f5de2bd8ac2caa2e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1296355474548999617112964743781959404048719505325143345947363039439577411966506437116383390684609850540947230627540137398997214109204343841993162830823404917357 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151 : Int) * 100000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P03AtanShifted.hi) = N3.frac (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) - (1296355474528910826945836069212129485599613660170283225009383932034816554014312162402556381618016064058395572035524933637561728215688255294793565504270454959507 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857 : Int) * 200000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P03AtanShifted.lo) = N3.frac (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G019082P03AtanPositive.lo = N3.frac (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53bf71cab45abb76
  have hBridge46 : q11EdgeS001G019082P03AtanPositive.hi = N3.frac (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85cf1a6a7bf5caad
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G019082P03AtanShifted.hi) = q11EdgeS001G019082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G019082P03AtanShifted.lo) = q11EdgeS001G019082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G019082P03AtanValue_exact : atanI q11EdgeS001G019082P03AtanArgument = q11EdgeS001G019082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G019082P03AtanArgument q11EdgeS001G019082P03AtanMagnitude q11EdgeS001G019082P03AtanPositive q11EdgeS001G019082P03AtanValue
    q11EdgeS001G019082P03AtanMagnitude_exact q11EdgeS001G019082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P03AtanArgument = N3.frac (139045569909030261711) (8170225503125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8170225503125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8170225503124999999 rfl
  have hInt7 : (0 : Int) * 8170225503125000000 ≤ (139045569909030261711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139045569909030261711 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G019082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G019082P03AtanPositive.lo = N3.frac (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_53bf71cab45abb76
  have hBridge10 : q11EdgeS001G019082P03AtanPositive.hi = N3.frac (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85cf1a6a7bf5caad
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1662576453070 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 289863509062962526565001938202769290344505087886346189566387842732861980245130371495033267169332028206528020494708400792648676853223899889937576672330834788587535535676850176 rfl
  have hInt13 : (637027495250099571687541967971943895327408198998965766912203791846285193761820744490058169139756616431476881246791477479798520223166901751496561072885561268072099500194406151 : Int) * 1099511627776 < ((1662576453070 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 131421862173270932105695575778942720545776743439396248840111756341110439352151243718443593713011836818791095752508580346237584064231550196025804828421856411412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS001G019082P03AtanPositive.lo) = N3.frac (1662576453070) 1099511627776 := root129_rdn_cert (1662576453070 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1662576453072 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 289870604908512230639821453445714716993018840959971438182805354140759805474940139991491287021792067583110603495290225573489494034563364495094381751530159203696921888300204031 rfl
  have hInt17 : (637027495250482734954249695536320365935907290610066574756762529559065503128539565169026111092071061511682290045222041481160991618717182071680730790836351510556855677717700857 : Int) * 1099511627776 ≤ (1662576453072 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 131414766327721228030876060535997293897262990365771000223694244933212614122341475221985573860551797442208512751926755565396766882892085590868999749222531996303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS001G019082P03AtanPositive.hi) = N3.frac (1662576453072) 1099511627776 := root129_rup_cert (1662576453072 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G019082P03AtanValue.lo = N3.frac (831288226535) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G019082P03AtanValue.hi = N3.frac (103911028317) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1662576453070 : Int) * 549755813888 = (831288226535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G019082P03AtanPositive.lo) = q11EdgeS001G019082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1662576453072 : Int) * 68719476736 = (103911028317 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G019082P03AtanPositive.hi) = q11EdgeS001G019082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G019082P03 : EV := ⟨⟨((-327115017479 : Rat) / 549755813888), ((-654230034953 : Rat) / 1099511627776)⟩, ⟨((316731700851 : Rat) / 549755813888), ((1266926803409 : Rat) / 2199023255552)⟩, ⟨((831288226535 : Rat) / 549755813888), ((103911028317 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G019082P03AtU_exact : edge q11EdgeS001G019082P03U q11EdgeS001G019082Y = q11EdgeS001G019082P03 := by
  refine q11Edge082_exact q11EdgeS001G019082P03U q11EdgeS001G019082Y q11EdgeS001G019082P03LogArgument q11EdgeS001G019082P03AtanArgument q11EdgeS001G019082P03LogValue q11EdgeS001G019082P03AtanValue q11EdgeS001G019082P03
    q11EdgeS001G019082P03LogArgument_exact q11EdgeS001G019082P03AtanArgument_exact q11EdgeS001G019082P03LogValue_exact q11EdgeS001G019082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G019082P03U = N3.frac (139045569909030261711) (78287932263892851250) := rfl
  have hBridge5 : q11EdgeS001G019082Y = N3.frac (6536180402500000) (62630345811114281) := rfl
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
  have hInt17 : 0 < (78287932263892851250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78287932263892851249 rfl
  have hInt18 : (0 : Int) * 78287932263892851250 ≤ (139045569909030261711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139045569909030261711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G019082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62630345811114281 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62630345811114280 rfl
  have hInt22 : (0 : Int) * 62630345811114281 ≤ (6536180402500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6536180402500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G019082P03LogValue.lo = N3.frac (316731700851) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G019082P03LogValue.hi = N3.frac (1266926803409) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (316731700851 : Int) * (549755813888 : Int) = (316731700851 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.lo) = N3.frac (316731700851) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1266926803409 : Int) * (2199023255552 : Int) = (1266926803409 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.hi) = N3.frac (1266926803409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G019082P03AtanValue.lo = N3.frac (831288226535) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G019082P03AtanValue.hi = N3.frac (103911028317) (68719476736) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((316731700851 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-233024113037 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.lo) - (1 : Rat)) = N3.frac (-233024113037) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78287932263892851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43039245919345028834168668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139045569909030261711 : Int) * (-233024113037 : Int) * (43039245919345028834168668160000 : Int) = (-32400970599775953511997757026307 : Int) * 78287932263892851250 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32400970599775953511997757026307) (43039245919345028834168668160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6536180402500000 : Int) * (831288226535 : Int) * (1075981147983625720854216704 : Int) = (169795306722095233760546875 : Int) * 62630345811114281 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G019082Y * q11EdgeS001G019082P03AtanValue.lo) = N3.frac (169795306722095233760546875) (1075981147983625720854216704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43039245919345028834168668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075981147983625720854216704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43039245919345028834168668160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32400970599775953511997757026307 : Int) * 1075981147983625720854216704 + (169795306722095233760546875 : Int) * 43039245919345028834168668160000) * (43039245919345028834168668160000 : Int) = (-25609158330892144161575882026307 : Int) * 43039245919345028834168668160000 * 1075981147983625720854216704 := rfl
  have hBridge57 : ((q11EdgeS001G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P03AtanValue.lo)) = N3.frac (-25609158330892144161575882026307) (43039245919345028834168668160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1266926803409 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-932096452143 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.hi) - (1 : Rat)) = N3.frac (-932096452143) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78287932263892851250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139045569909030261711 : Int) * (-932096452143 : Int) * (172156983677380115336674672640000 : Int) = (-129603882398408586198445876796673 : Int) * 78287932263892851250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.hi) - (1 : Rat))) = N3.frac (-129603882398408586198445876796673) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62630345811114281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134497643497953215106777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6536180402500000 : Int) * (103911028317 : Int) * (134497643497953215106777088 : Int) = (21224413340287436174765625 : Int) * 62630345811114281 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G019082Y * q11EdgeS001G019082P03AtanValue.hi) = N3.frac (21224413340287436174765625) (134497643497953215106777088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134497643497953215106777088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172156983677380115336674672640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-129603882398408586198445876796673 : Int) * 134497643497953215106777088 + (21224413340287436174765625 : Int) * 172156983677380115336674672640000) * (172156983677380115336674672640000 : Int) = (-102436633322840667894745876796673 : Int) * 172156983677380115336674672640000 * 134497643497953215106777088 := rfl
  have hBridge77 : ((q11EdgeS001G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P03AtanValue.hi)) = N3.frac (-102436633322840667894745876796673) (172156983677380115336674672640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43039245919345028834168668160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-654230034958 : Int) * 43039245919345028834168668160000 ≤ (-25609158330892144161575882026307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6524409256532955097350713376768 rfl
  have hInt80 : (-25609158330892144161575882026307 : Int) * 1099511627776 < ((-654230034958 : Int)+1) * 43039245919345028834168668160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36514836662812073736817954783231 rfl
  have hBridge81 : (rdn ((q11EdgeS001G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P03AtanValue.lo))) = N3.frac (-654230034958) 1099511627776 := root129_rdn_cert (-654230034958 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172156983677380115336674672640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-654230034953 : Int)-1) * 172156983677380115336674672640000 < (-102436633322840667894745876796673 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137813838614160524819428647370751 rfl
  have hInt84 : (-102436633322840667894745876796673 : Int) * 1099511627776 ≤ (-654230034953 : Int) * 172156983677380115336674672640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34343145063219590517246025269248 rfl
  have hBridge85 : (rup ((q11EdgeS001G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P03AtanValue.hi))) = N3.frac (-654230034953) 1099511627776 := root129_rup_cert (-654230034953 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G019082P03.g.lo = N3.frac (-327115017479) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-654230034958 : Int) * 549755813888 = (-327115017479 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P03AtanValue.lo))) = q11EdgeS001G019082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G019082P03.g.hi = N3.frac (-654230034953) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-654230034953 : Int) * 1099511627776 = (-654230034953 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G019082Y * q11EdgeS001G019082P03AtanValue.hi))) = q11EdgeS001G019082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G019082P03.l.lo = N3.frac (316731700851) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (316731700851 : Int) * 549755813888 = (316731700851 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.lo) = q11EdgeS001G019082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G019082P03.l.hi = N3.frac (1266926803409) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1266926803409 : Int) * 2199023255552 = (1266926803409 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G019082P03LogValue.hi) = q11EdgeS001G019082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G019082P03.a.lo = N3.frac (831288226535) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (831288226535 : Int) * 549755813888 = (831288226535 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G019082P03AtanValue.lo = q11EdgeS001G019082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G019082P03.a.hi = N3.frac (103911028317) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (103911028317 : Int) * 68719476736 = (103911028317 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G019082P03AtanValue.hi = q11EdgeS001G019082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G019082P03_exact : edge (q11EdgeS001G019082X - pinnedEdge 3) q11EdgeS001G019082Y = q11EdgeS001G019082P03 := by
  rw [q11EdgeS001G019082P03U_exact]
  exact q11EdgeS001G019082P03AtU_exact

end Li2Lean.P0.Q11Data
end
